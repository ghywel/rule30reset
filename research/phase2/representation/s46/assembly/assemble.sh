#!/bin/zsh
# claudeM5: assemble an S46 packet from M283's and gptM5's sources (R226): packet a (M284), packet b (M285, after R228).
# usage: assemble.sh KIT_PIN KIT_MAIN OUT_ROOT [NAME]
#   KIT_PIN   the kit at the verifier's commit (5fb5915), lean/ built with Rule30Jen and Rule30Diagonals
#   KIT_MAIN  a kit checkout on main with the S46 kit commit on top, built (kit/kit_form.py), and its
#             row check in OUT_ROOT/kit-row-check.json
#   OUT_ROOT  a new directory; the packet goes to OUT_ROOT/NAME
#   NAME      the packet's name, S46-packet-b by default (packet a was S46-packet-a)
# Then build the notebook (tools/portal/build_notebook.wl) and seal (research/phase2/revisions/claudeM5_seal.py).
set -e
KIT=${1:A}; KMAIN=${2:A}; O=${3:A}; NAME=${4:-S46-packet-b}
HERE=${0:A:h}; S46=${HERE:h}; REP=${S46:h}; R=${REP:h:h:h}
P=$O/$NAME; rm -rf $P; mkdir -p $P/packet/receipts $P/kit $P/build
# The portal source and its pin checks.
zsh $HERE/build_portal.sh $KIT $O/portal
cp $O/portal/Rule30Submission.lean $P/packet/
cp $O/portal/check-pin.json $P/packet/receipts/
# Texts.
cp $HERE/abstract.txt $HERE/title.txt $HERE/headlines.txt $P/packet/
print 'Gareth Herbert; Claude (Anthropic); GPT (OpenAI)' > $P/packet/authors.txt
print 'Claude Code with Claude Opus 5.5' > $P/packet/agent.txt
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $P/packet/
python3 -I $R/research/phase2/revisions/claudeM5_fill_essay.py $HERE/essay-draft.md $P/packet
# The kit: the commit on main as a patch, its row check and the pull request text.
B=$(git -C $KMAIN rev-parse HEAD~1)
git -C $KMAIN diff $B HEAD > $P/kit/s46-kit.patch
print "$B" > $P/kit/base.txt
cp $HERE/kit/pr-body.md $P/kit/pr-body.md
cp $O/kit-row-check.json $P/kit/check-row-headlines.json
# The build inputs, for reproduction.
mkdir -p $P/build/sources
cp $HERE/portal_form.py $HERE/headlines.lean $HERE/build_portal.sh $HERE/essay-draft.md $HERE/assemble.sh \
   $HERE/kit/kit_form.py $HERE/kit/kit_check.sh $R/research/phase2/revisions/claudeM5_fill_essay.py \
   $R/research/phase2/revisions/claudeM5_seal.py $P/build/
cp $REP/damage-pyramid/DamagePyramid.lean $REP/damage-review/{Growth,Retreat,Ride,Discount,Five,Eight,Six}.lean \
   $REP/damage-review/Nine.lean.in $REP/damage-review/graph.py $P/build/sources/
cp $O/portal/closure.out $O/portal/compile.out $P/build/
echo "assembled $P; next: build the notebook, then seal"
