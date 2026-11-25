//-----------------------------------------------------------------------------
/** @file libpentobi_gtp/GtpEngine.cpp
    @author Markus Enzenberger
    @copyright GNU General Public License version 3 or later */
//-----------------------------------------------------------------------------

#include "GtpEngine.h"

#include <algorithm>
#include <array>
#include <fstream>
#include <set>
#include "libboardgame_base/CpuTime.h"
#include "libboardgame_base/Log.h"
#include "libboardgame_base/RandomGenerator.h"
#include "libboardgame_base/SgfUtil.h"
#include "libboardgame_base/TreeReader.h"
#include "libpentobi_base/MoveMarker.h"
#include "libpentobi_base/PentobiTreeWriter.h"

namespace libpentobi_gtp {

using namespace std;
using libboardgame_base::RandomGenerator;
using libboardgame_base::TreeReader;
using libboardgame_gtp::Failure;
using libpentobi_base::Grid;
using libpentobi_base::Move;
using libpentobi_base::MoveList;
using libpentobi_base::MoveMarker;
using libpentobi_base::PentobiTreeWriter;
using libpentobi_base::Point;
using libpentobi_base::SgfNode;

//-----------------------------------------------------------------------------

namespace {

class SetboardReader : public TreeReader
{
public:
    explicit SetboardReader(const Board& board) : m_board(board)
    {
        m_cells.fill(-1);
    }

    void on_begin_tree(bool is_root) override
    {
        if (! is_root)
            throw ReadError("variations are not allowed");
        TreeReader::on_begin_tree(is_root);
    }

    void on_begin_node(bool is_root) override
    {
        if (! is_root)
            throw ReadError("child nodes are not allowed");
        TreeReader::on_begin_node(is_root);
    }

    void on_property(const string& id, const vector<string>& values) override
    {
        if (! m_properties.insert(id).second)
            throw ReadError("duplicate property");
        if (id == "GM")
        {
            if (values.size() != 1 || values[0] != "Blokus")
                throw ReadError("expected GM[Blokus]");
        }
        else if (id == "PL")
        {
            if (values.size() != 1 || values[0].size() != 1
                || values[0][0] < '1' || values[0][0] > '4')
                throw ReadError("invalid player");
        }
        else if (id.size() == 2 && id[0] == 'A'
                 && id[1] >= '1' && id[1] <= '4')
        {
            if (values.empty() || values.size() > 21)
                throw ReadError("invalid number of pieces");
            unsigned color = id[1] - '1';
            set<unsigned> pieces;
            for (const auto& value : values)
            {
                vector<unsigned> cells;
                size_t pos = 0;
                while (pos < value.size())
                {
                    if (value[pos] < 'a' || value[pos] > 't')
                        throw ReadError("invalid coordinate");
                    unsigned x = value[pos++] - 'a';
                    if (pos == value.size() || value[pos] < '1'
                        || value[pos] > '9')
                        throw ReadError("invalid coordinate");
                    unsigned y = value[pos++] - '0';
                    if (pos < value.size() && value[pos] >= '0'
                        && value[pos] <= '9')
                        y = y * 10 + value[pos++] - '0';
                    if (y > 20 || (pos < value.size() && value[pos] != ','))
                        throw ReadError("invalid coordinate");
                    unsigned cell = (y - 1) * 20 + x;
                    if (m_cells[cell] != -1
                        || find(cells.begin(), cells.end(), cell) != cells.end())
                        throw ReadError("overlapping cells");
                    cells.push_back(cell);
                    if (cells.size() > 5)
                        throw ReadError("piece too large");
                    if (pos < value.size() && ++pos == value.size())
                        throw ReadError("invalid coordinate");
                }
                Move mv;
                if (cells.empty() || ! m_board.from_string(mv, value)
                    || mv.is_null())
                    throw ReadError("invalid piece");
                if (! pieces.insert(m_board.get_move_piece(mv).to_int()).second)
                    throw ReadError("piece played twice");
                int index = static_cast<int>(m_piece_colors.size());
                m_piece_colors.push_back(color);
                for (auto cell : cells)
                    m_cells[cell] = index;
            }
        }
        else
            throw ReadError("unknown property");
        TreeReader::on_property(id, values);
    }

    void validate() const
    {
        if (m_properties.count("GM") == 0 || m_properties.count("PL") == 0)
            throw ReadError("GM and PL are required");
        vector<vector<unsigned>> edges(m_piece_colors.size());
        for (int y = 0; y < 20; ++y)
            for (int x = 0; x < 20; ++x)
            {
                int piece = m_cells[y * 20 + x];
                if (piece < 0)
                    continue;
                for (int dy = -1; dy <= 1; ++dy)
                    for (int dx = -1; dx <= 1; ++dx)
                    {
                        if ((dx == 0 && dy == 0) || x + dx < 0
                            || x + dx >= 20 || y + dy < 0 || y + dy >= 20)
                            continue;
                        int other = m_cells[(y + dy) * 20 + x + dx];
                        if (other < 0 || other == piece
                            || m_piece_colors[other] != m_piece_colors[piece])
                            continue;
                        if (dx == 0 || dy == 0)
                            throw ReadError("same-color pieces touch at an edge");
                        edges[piece].push_back(other);
                    }
            }
        constexpr array<unsigned, 4> corners = {380, 399, 19, 0};
        vector<bool> seen(m_piece_colors.size(), false);
        for (unsigned color = 0; color < 4; ++color)
        {
            if (find(m_piece_colors.begin(), m_piece_colors.end(), color)
                == m_piece_colors.end())
                continue;
            int root = m_cells[corners[color]];
            if (root < 0 || m_piece_colors[root] != color)
                throw ReadError("missing starting corner");
            vector<unsigned> pending = {static_cast<unsigned>(root)};
            seen[root] = true;
            for (size_t i = 0; i < pending.size(); ++i)
                for (auto next : edges[pending[i]])
                    if (! seen[next])
                    {
                        seen[next] = true;
                        pending.push_back(next);
                    }
        }
        if (find(seen.begin(), seen.end(), false) != seen.end())
            throw ReadError("disconnected pieces");
    }

private:
    const Board& m_board;
    set<string> m_properties;
    array<int, 400> m_cells;
    vector<unsigned> m_piece_colors;
};

} // namespace

//-----------------------------------------------------------------------------

GtpEngine::GtpEngine(Variant variant)
    : m_game(make_unique<Game>(variant))
{
    add("all_legal", &GtpEngine::cmd_all_legal);
    add("clear_board", &GtpEngine::cmd_clear_board);
    add("cputime", &GtpEngine::cmd_cputime);
    add("final_score", &GtpEngine::cmd_final_score);
    add("loadsgf", &GtpEngine::cmd_loadsgf);
    add("point_integers", &GtpEngine::cmd_point_integers);
    add("move_info", &GtpEngine::cmd_move_info);
    add("p", &GtpEngine::cmd_p);
    add("param_base", &GtpEngine::cmd_param_base);
    add("play", &GtpEngine::cmd_play);
    add("savesgf", &GtpEngine::cmd_savesgf);
    add("set_board", &GtpEngine::cmd_set_board);
    add("set_game", &GtpEngine::cmd_set_game);
    add("set_random_seed", &GtpEngine::cmd_set_random_seed);
    add("showboard", &GtpEngine::cmd_showboard);
    add("undo", &GtpEngine::cmd_undo);
}

void GtpEngine::board_changed() const
{
    if (m_show_board)
        LIBBOARDGAME_LOG(get_board());
}

void GtpEngine::cmd_all_legal(Arguments args, Response& response)
{
    auto& bd = get_board();
    auto moves = make_unique<MoveList>();
    auto marker = make_unique<MoveMarker>();
    bd.gen_moves(get_color_arg(args), *marker, *moves);
    for (auto mv : *moves)
        response << bd.to_string(mv, false) << '\n';
}

void GtpEngine::cmd_clear_board()
{
    m_game->init();
    board_changed();
}

void GtpEngine::cmd_cputime(Response& response)
{
    auto time = libboardgame_base::cpu_time();
    if (time < 0)
        throw Failure("cannot determine cpu time");
    response << time;
}

void GtpEngine::cmd_final_score(Response& response)
{
    auto& bd = get_board();
    if (get_nu_players(bd.get_variant()) > 2)
    {
        for (Color c : bd.get_colors())
            response << bd.get_points(c) << ' ';
    }
    else
    {
        auto score = bd.get_score_twoplayer(Color(0));
        if (score > 0)
            response << "B+" << score;
        else if (score < 0)
            response << "W+" << (-score);
        else
            response << "0";
    }
}

void GtpEngine::cmd_g(Response& response)
{
    genmove(get_board().get_effective_to_play(), response);
}

void GtpEngine::cmd_genmove(Arguments args, Response& response)
{
    genmove(get_color_arg(args), response);
}

void GtpEngine::cmd_loadsgf(Arguments args)
{
    args.check_size_less_equal(2);
    auto file = args.get<string>(0);
    unsigned move_number = 0;
    if (args.get_size() == 2)
        move_number = args.get_min<unsigned>(1, 1);
    try
    {
        TreeReader reader;
        reader.read(file);
        auto tree = reader.move_tree();
        m_game->init(tree);
        const SgfNode* node = nullptr;
        if (move_number > 0)
            node = m_game->get_tree().get_node_before_move_number(move_number - 1);
        if (node == nullptr)
            node = &get_last_node(m_game->get_root());
        m_game->goto_node(*node);
        board_changed();
    }
    catch (const runtime_error& e)
    {
        throw Failure(e.what());
    }
}

void GtpEngine::cmd_set_board(Arguments args)
{
    auto token = args.get();
    if (get_board().get_variant() != Variant::classic)
        throw Failure("set_board requires Classic");
    if (token.size() > 4096 || token != args.get_line())
        throw Failure("expected one compact SGF token");
    for (unsigned char c : token)
        if (c < 33 || c > 126 || c == '"' || c == '\\' || c == '#')
            throw Failure("invalid character in SGF token");
    try
    {
        istringstream in{string(token)};
        SetboardReader reader(get_board());
        reader.read(in);
        if (in.peek() != char_traits<char>::eof())
            throw Failure("trailing text");
        reader.validate();
        auto tree = reader.move_tree();
        Color to_play(tree->get_property("PL")[0] - '1');
        auto game = make_unique<Game>(Variant::classic);
        game->init(tree);
        game->set_to_play(to_play);
        m_game.swap(game);
        board_changed();
    }
    catch (const runtime_error& e)
    {
        throw Failure(e.what());
    }
}

/** Return move info of a move given by its integer or string representation. */
void GtpEngine::cmd_move_info(Arguments args, Response& response)
{
    auto& bd = get_board();
    Move mv;
    try
    {
        mv = Move(args.get<Move::IntType>());
    }
    catch (const Failure&)
    {
        if (! bd.from_string(mv, args.get<string>()))
        {
            ostringstream msg;
            msg << "invalid argument '" << args.get()
                << "' (expected move or move ID)";
            throw Failure(msg.str());
        }
    }
    auto& geo = bd.get_geometry();
    auto piece = bd.get_move_piece(mv);
    auto& info_ext_2 = bd.get_move_info_ext_2(mv);
    response
        << "\n"
        << "ID:     " << mv.to_int() << "\n"
        << "Piece:  " << static_cast<int>(piece.to_int())
        << " (" << bd.get_piece_info(piece).get_name() << ")\n"
        << "Points:";
    for (auto p : bd.get_move_points(mv))
        response << ' ' << geo.to_string(p);
    response
        << "\n"
        << "BrkSym: " << info_ext_2.breaks_symmetry << "\n"
        << "SymMv:  " << bd.to_string(info_ext_2.symmetric_move);
}

void GtpEngine::cmd_p(Arguments args)
{
    play(get_board().get_to_play(), args, 0);
}

void GtpEngine::cmd_param_base(Arguments args, Response& response)
{
    if (args.get_size() == 0)
        response
            << "resign " << m_resign << '\n';
    else
    {
        args.check_size(2);
        auto name = args.get(0);
        if (name == "resign")
            m_resign = args.get<bool>(1);
        else
        {
            ostringstream msg;
            msg << "unknown parameter '" << name << "'";
            throw Failure(msg.str());
        }
    }
}

void GtpEngine::cmd_play(Arguments args)
{
    play(get_color_arg(args, 0), args, 1);
}

void GtpEngine::cmd_point_integers(Response& response)
{
    auto& geo = get_board().get_geometry();
    Grid<Point::IntType> grid;
    for (Point p : geo)
        grid[p] = p.to_int();
    response << '\n' << grid.to_string(geo);
}

void GtpEngine::cmd_reg_genmove(Arguments args, Response& response)
{
    RandomGenerator::set_global_seed_last();
    Move move = get_player().genmove(get_board(), get_color_arg(args));
    if (move.is_null())
        throw Failure("player failed to generate a move");
    response << get_board().to_string(move, false);
}

void GtpEngine::cmd_savesgf(Arguments args)
{
    ofstream out(args.get<string>());
    PentobiTreeWriter writer(out, m_game->get_tree());
    writer.set_indent(1);
    writer.write();
    if (! out)
        throw Failure(strerror(errno));
}

/** Set the game variant.
    Argument: game variant as in GM property of Pentobi SGF files
    <br>
    This command is similar to the command that is used by Quarry
    (http://home.gna.org/quarry/) to set a game at GTP engines that support
    multiple games. */
void GtpEngine::cmd_set_game(Arguments args)
{
    Variant variant;
    string line(&*args.get_line().begin(), args.get_line().size());
    if (! parse_variant(line, variant))
        throw Failure("invalid argument");
    m_game->init(variant);
    board_changed();
}

/** Set global random seed.
    Arguments: random seed */
void GtpEngine::cmd_set_random_seed(Arguments args)
{
    RandomGenerator::set_global_seed(args.get<RandomGenerator::ResultType>());
}

void GtpEngine::cmd_showboard(Response& response)
{
    response << '\n' << get_board();
}

void GtpEngine::cmd_undo()
{
    auto& bd = get_board();
    if (bd.get_nu_moves() == 0)
        throw Failure("cannot undo");
    m_game->undo();
    if (&m_game->get_current() == &m_game->get_root()
        && ! m_game->has_setup() && m_game->get_root().has_property("PL"))
        m_game->set_to_play(Game::get_to_play_default(*m_game));
    board_changed();
}

void GtpEngine::genmove(Color c, Response& response)
{
    auto& bd = get_board();
    auto& player = get_player();
    auto mv = player.genmove(bd, c);
    if (mv.is_null())
    {
        response << "pass";
        return;
    }
    if (! bd.is_legal(c, mv))
    {
        ostringstream msg;
        msg << "player generated illegal move: " << bd.to_string(mv);
        throw Failure(msg.str());
    }
    if (m_resign && player.resign())
    {
        response << "resign";
        return;
    }
    m_game->play(c, mv, true);
    response << bd.to_string(mv, false);
    board_changed();
}

Color GtpEngine::get_color_arg(Arguments args) const
{
    if (args.get_size() > 1)
        throw Failure("too many arguments");
    return get_color_arg(args, 0);
}

Color GtpEngine::get_color_arg(Arguments args, unsigned i) const
{
    string s = args.get_tolower(i);
    auto& bd = get_board();
    auto variant = bd.get_variant();
    if (get_nu_colors(variant) == 2)
    {
        if (s == "blue" || s == "black" || s == "b")
            return Color(0);
        if (s == "green" || s == "white" || s == "w")
            return Color(1);
    }
    else
    {
        if (s == "1" || s == "blue")
            return Color(0);
        if (s == "2" || s == "yellow")
            return Color(1);
        if (s == "3" || s == "red")
            return Color(2);
        if (s == "4" || s == "green")
            return Color(3);
    }
    throw Failure("invalid color argument '" + s + "'");
}

PlayerBase& GtpEngine::get_player() const
{
    if (m_player == nullptr)
        throw Failure("no player set");
    return *m_player;
}

void GtpEngine::on_handle_cmd_begin()
{
    libboardgame_base::flush_log();
}

void GtpEngine::play(Color c, Arguments args, unsigned arg_move_begin)
{
    auto& bd = get_board();
    if (bd.get_nu_moves() >= Board::max_moves)
        throw Failure("too many moves");
    Move mv;
    if (arg_move_begin == 0)
    {
        auto line = args.get_line();
        if (! bd.from_string(mv, string(&*line.begin(), line.size())))
            throw Failure("invalid move");
    }
    else
    {
        auto line = args.get_remaining_line(arg_move_begin - 1);
        if (! bd.from_string(mv, string(&*line.begin(), line.size())))
            throw Failure("invalid move");
    }
    if (mv.is_null())
        throw Failure("play pass not supported (anymore)");
    // Board::play() can handle illegal moves at arbitrary positions, even
    // overlapping, but it does not check (for performance reasons) if the
    // piece-left count is already zero.
    if (! bd.is_piece_left(c, bd.get_move_piece(mv)))
        throw Failure("piece already played");
    if (! bd.is_legal(c, mv))
        throw Failure("illegal move");
    m_game->play(c, mv, true);
    board_changed();
}

void GtpEngine::set_player(PlayerBase& player)
{
    m_player = &player;
    add("genmove", &GtpEngine::cmd_genmove);
    add("g", &GtpEngine::cmd_g);
    add("reg_genmove", &GtpEngine::cmd_reg_genmove);
}

void GtpEngine::set_show_board(bool enable)
{
    if (enable && ! m_show_board)
        LIBBOARDGAME_LOG(get_board());
    m_show_board = enable;
}

//-----------------------------------------------------------------------------

} // namespace libpentobi_gtp
