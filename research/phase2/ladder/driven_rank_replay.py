"""Replay every two-bit drive. Update each bit by Rule 30's truth table."""

import argparse


def next_word(driver, word):
    source = word + 1024 * driver
    return sum(((30 >> ((source >> bit) & 7)) & 1) << bit for bit in range(10))


def replay(horizon):
    table = [[next_word(d, x) for x in range(1024)] for d in range(4)]
    largest = [0] * (horizon + 1)
    witness = [""] * (horizon + 1)

    def visit(word, states):
        tick = len(word)
        if len(states) > largest[tick]:
            largest[tick] = len(states)
            witness[tick] = word
        if tick < horizon:
            for driver, mapping in enumerate(table):
                visit(word + str(driver), {mapping[x] for x in states})

    visit("", set(range(1024)))
    for i, (rank, word) in enumerate(zip(largest, witness)):
        print(i, rank, word)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("horizon", type=int)
    replay(parser.parse_args().horizon)
