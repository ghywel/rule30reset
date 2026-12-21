#!/bin/zsh
# claudeM5: assemble the S52 packet: gptM5's sharp-prefix module (R338, R340), with claudeM5's carrying read and
# last-deadline test (M315).
# usage: assemble.sh KIT_PIN KIT_MAIN OUT_ROOT [NAME]
#   KIT_PIN   the kit at the verifier's commit (5fb5915), lean/ built
#   KIT_MAIN  kit main with #780 and the S52 kit commit on top (kit/kit_form.py), its catalogue built
#   OUT_ROOT  a new directory; the packet goes to OUT_ROOT/NAME
#   NAME      the packet's name, S52-packet-b by default
# Then build the notebook (tools/portal/build_notebook.wl) and seal (research/phase2/revisions/claudeM5_seal.py).
set -e
KIT=${1:A}; KMAIN=${2:A}; O=${3:A}; NAME=${4:-S52-packet-b}
HERE=${0:A:h}; S52=${HERE:h}; TEN=${S52:h}; R=${TEN:h:h:h}
P=$O/$NAME; rm -rf $P; mkdir -p $P/packet/receipts $P/kit $P/build/sources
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
zsh $HERE/kit/kit_check.sh $KMAIN $O/kitcheck
B=$(git -C $KMAIN rev-parse HEAD~1)
git -C $KMAIN diff $B HEAD > $P/kit/s52-kit.patch
print "$B" > $P/kit/base.txt
cp $HERE/kit/pr-body.md $P/kit/pr-body.md
cp $O/kitcheck/kit-row-check.json $P/kit/check-row-headlines.json
cp $O/kitcheck/kit-headlines.txt $P/kit/headlines.txt
cp $O/kitcheck/kitscope.txt $P/kit/kitscope.txt
# The build inputs, for reproduction.
cp $S52/proposal/portal_form.py $S52/proposal/verify.sh $HERE/build_portal.sh $HERE/essay-draft.md $HERE/assemble.sh $HERE/kit/kit_form.py \
   $HERE/kit/kit_check.sh $HERE/kit/row.md $R/research/phase2/revisions/claudeM5_fill_essay.py \
   $R/research/phase2/revisions/claudeM5_seal.py $P/build/
cp $S52/proposal/Rule30SharpPrefix.lean $S52/proposal/examples.py $TEN/deadlines/dominance.py \
   $TEN/deadlines/dominance.txt $TEN/shortest/table.txt $P/build/sources/
cp $O/portal/closure.out $O/portal/compile.out $P/build/
rm -rf $HERE/__pycache__ $HERE/kit/__pycache__
echo "assembled $P; next: build the notebook, then seal"
