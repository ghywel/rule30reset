#!/bin/zsh
# claudeM5 (S57 assembly, M334, packet b M335): assemble the S57 packet: gptM5's clock reach module (R407–R409) in its kit and
# portal forms, with claudeM5's carrying read and research block (M334).
# usage: assemble.sh KIT_PIN KIT_MAIN KIT_FORK OUT_ROOT [NAME]
#   KIT_PIN   the kit at the verifier's commit (5fb5915), lean/ built
#   KIT_MAIN  a kit clone at 2c7ae5e with the import closure of Rule30ClockReach built (fidelity check)
#   KIT_FORK  kit main with the S57 kit commit on top (kit/kit_form.py), its catalogue built
#   OUT_ROOT  a new directory; the packet goes to OUT_ROOT/NAME
#   NAME      the packet's name, S57-packet-b by default
# Then build the notebook (tools/portal/build_notebook.wl) and seal (research/phase2/revisions/claudeM5_seal.py).
set -e
KIT=${1:A}; KMAIN=${2:A}; KFORK=${3:A}; O=${4:A}; NAME=${5:-S57-packet-b}; mkdir -p $O
HERE=${0:A:h}; S57=${HERE:h}; R=${S57:h:h:h:h}; SRC=$R/research/phase2/half/paired/front
P=$O/$NAME; rm -rf $P; mkdir -p $P/packet/receipts $P/kit $P/build/sources $P/review
# The two checks are independent and run side by side. TEXTS=1 reuses their finished results for the same sources
# when only the texts have changed.
if [ -n "$TEXTS" ]; then
  cmp $O/portal/Rule30Submission.lean $HERE/Rule30Submission.lean
  [ "$(cat $O/kitcheck/commit.txt)" = "$(git -C $KFORK rev-parse HEAD)" ]
else
  zsh $HERE/build_portal.sh $KIT $KMAIN $O/portal > $O/portal.log 2>&1 & p1=$!
  zsh $HERE/kit/kit_check.sh $KFORK $O/kitcheck > $O/kitcheck.log 2>&1 & p2=$!
  wait $p1 || { cat $O/portal.log; exit 1; }
  wait $p2 || { cat $O/kitcheck.log; exit 1; }
  git -C $KFORK rev-parse HEAD > $O/kitcheck/commit.txt
fi
cat $O/portal.log $O/kitcheck.log
cp $O/portal/Rule30Submission.lean $P/packet/
cp $O/portal/check-pin.json $O/portal/fidelity.txt $P/packet/receipts/
for s in 8192 6144 4096; do cp $O/portal/deep-$s.txt $P/packet/receipts/deep-scan-$s.txt; done
cp $HERE/abstract.txt $SRC/title.txt $P/packet/
cp $HERE/headlines.txt $P/packet/headlines.txt
print 'Gareth Herbert; Claude (Anthropic); GPT (OpenAI)' > $P/packet/authors.txt
print 'Claude Code with Claude Opus 5.6' > $P/packet/agent.txt
cp $R/tools/portal/post.sh $R/tools/portal/post.wl $P/packet/
python3 -I $HERE/essay_form.py > $O/essay-draft.md
cmp $O/essay-draft.md $HERE/essay-draft.md
python3 -I $R/research/phase2/revisions/claudeM5_fill_essay.py $HERE/essay-draft.md $P/packet
B=$(git -C $KFORK rev-parse HEAD~1)
git -C $KFORK diff $B HEAD > $P/kit/s57-kit.patch
print "$B" > $P/kit/base.txt
cp $HERE/kit/pr-body.md $P/kit/pr-body.md
cp $O/kitcheck/kit-row-check.json $P/kit/check-row-headlines.json
cp $O/kitcheck/kit-headlines.txt $P/kit/headlines.txt
cp $O/kitcheck/kitscope.txt $P/kit/kitscope.txt
cp $HERE/portal_form.py $HERE/build_portal.sh $HERE/carry.py $HERE/carry-base.txt $HERE/reach.lean $HERE/fidelity.lean \
   $HERE/fid_compare.py $HERE/essay_form.py $HERE/essay-draft.md $HERE/example.md $HERE/abstract.txt $HERE/assemble.sh $HERE/Rule30ClockReach.lean \
   $HERE/kit/kit_form.py $HERE/kit/gap_block.lean $HERE/kit/kit_check.sh $HERE/kit/row.md \
   $R/research/phase2/revisions/claudeM5_fill_essay.py $R/research/phase2/revisions/claudeM5_seal.py $P/build/
cp $SRC/ClockReach.lean $SRC/README.md $SRC/proposal.md $SRC/verified.txt $SRC/observed.py $SRC/SHA256SUMS $P/build/sources/
print 'An extract of research/phase2/half/paired/front in the repository. SHA256SUMS lists that whole folder, so it names\nfiles that are not copied here. The packet itself is covered by the SHA256SUMS at its root.' > $P/build/sources/EXTRACT.txt
cp $S57/review/README.md $S57/review/extension_cost.py $S57/review/extension_cost.txt $S57/review/returns.c \
   $S57/review/returns.txt $S57/review/KitAlready.lean $P/review/
mkdir -p $P/review/slab; cp $S57/review/slab/*(.) $P/review/slab/
cp $O/portal/closure.out $O/portal/compile.out $P/build/
echo "assembled $P; next: build the notebook, then seal"
