#!/bin/zsh
# claudeM5: assemble the S54 packet: gptM5's quiet-stretch results (R354-R356, R359), with claudeM5's carrying reads and
# the credits to Russell Foltz-Smith's research map and David L. Condrey's wall study (M325, M326).
# usage: assemble.sh KIT_CLONE KIT_MAIN OUT_ROOT [NAME]
#   KIT_CLONE  a kit clone holding commits 5fb5915 and 89a5cce, its lean/ built (verify.sh clones it twice)
#   KIT_MAIN   kit main with the S54 kit commit on top (kit/kit_form.py), its catalogue built
#   OUT_ROOT   a new directory; the packet goes to OUT_ROOT/NAME
#   NAME       the packet's name, S54-packet-c by default
# Then build the notebook (tools/portal/build_notebook.wl) and seal (research/phase2/revisions/claudeM5_seal.py).
set -e
KIT=${1:A}; KMAIN=${2:A}; O=${3:A}; NAME=${4:-S54-packet-c}
HERE=${0:A:h}; S54=${HERE:h}; TEN=${S54:h}; R=${TEN:h:h:h}
P=$O/$NAME; rm -rf $P; mkdir -p $P/packet/receipts $P/kit $P/build/sources $P/build/proofs
# The two proof forms in fresh clones (gptM5's verify.sh: pin and main, controls, scans, closure, scope and types),
# and the catalogue form, side by side.
bash $HERE/verify.sh $KIT $O/proofs > $O/proofs.log 2>&1 & p1=$!
zsh $HERE/kit/kit_check.sh $KMAIN $O/kitcheck > $O/kitcheck.log 2>&1 & p2=$!
wait $p1 || { cat $O/proofs.log; exit 1; }
wait $p2 || { cat $O/kitcheck.log; exit 1; }
cat $O/proofs.log $O/kitcheck.log
cmp $HERE/Rule30Submission.lean $O/proofs/portal/Rule30Submission.lean
cp $HERE/Rule30Submission.lean $P/packet/
cp $O/proofs/pin.json $P/packet/receipts/check-pin.json
# Texts.
cp $HERE/abstract.txt $HERE/title.txt $HERE/headlines.txt $P/packet/
print 'Gareth Herbert; Claude (Anthropic); GPT (OpenAI)' > $P/packet/authors.txt
print 'Claude Code with Claude Opus 5.6' > $P/packet/agent.txt
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $P/packet/
python3 -I $R/research/phase2/revisions/claudeM5_fill_essay.py $HERE/essay-draft.md $P/packet
# The kit: the commit on main as a patch, its row check and the pull request text.
B=$(git -C $KMAIN rev-parse HEAD~1)
git -C $KMAIN diff $B HEAD > $P/kit/s54-kit.patch
print "$B" > $P/kit/base.txt
cp $HERE/kit/pr-body.md $P/kit/pr-body.md
cp $O/kitcheck/kit-row-check.json $P/kit/check-row-headlines.json
cp $O/kitcheck/kit-headlines.txt $P/kit/headlines.txt
cp $O/kitcheck/kitscope.txt $P/kit/kitscope.txt
# Proof receipts beyond the pin check.
for f in main.json pin.replay main.replay 4096.log 8192.log closure.txt scope.txt pin.types main.types; do
  cp $O/proofs/$f $P/build/proofs/
done
# The build inputs and the finite programs, for reproduction.
cp $HERE/portal_form.py $HERE/verify.sh $HERE/essay-draft.md $HERE/assemble.sh $HERE/examples.py $HERE/splice.py \
   $HERE/brackets.py $HERE/kit/kit_form.py $HERE/kit/kit_check.sh $HERE/kit/row.md \
   $R/research/phase2/revisions/claudeM5_fill_essay.py $R/research/phase2/revisions/claudeM5_seal.py $P/build/
cp $HERE/Rule30Quiet.lean $HERE/Full.lean $P/build/sources/
mkdir -p $P/build/sources/schedule $P/build/sources/review $P/build/sources/four
cp $S54/release/advance/README.md $S54/release/advance/verify.py $S54/release/advance/verify.txt \
   $S54/release/advance/forced.py $S54/release/advance/forced.txt $P/build/sources/four/
for f in schedule.cpp independent.py late_entry.py project.py quiet.md README.md checks/schedule.txt \
         checks/independent.txt checks/entry.txt checks/projection.txt; do
  cp $TEN/schedule/$f $P/build/sources/schedule/${f:t}
done
cp $S54/review/witness.py $S54/review/witness.txt $S54/review/credit/*.py $S54/review/credit/*.txt $S54/review/finite/*.py $S54/review/finite/*.sh \
   $S54/review/finite/*.txt $P/build/sources/review/
rm -rf $HERE/__pycache__ $HERE/kit/__pycache__
echo "assembled $P; next: build the notebook, then seal"
