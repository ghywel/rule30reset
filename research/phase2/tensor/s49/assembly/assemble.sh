#!/bin/zsh
# claudeM5: assemble an S49 packet: gptM5's proposal (R271), claudeM5's omission section (M297) and gptM5's revision
# (R274). Packet a was M298; packet b (M299) carries the revision, through revision_form.py.
# usage: assemble.sh KIT_PIN KIT_MAIN OUT_ROOT [NAME]
#   KIT_PIN   the kit at the verifier's commit (5fb5915), lean/ built
#   KIT_MAIN  a kit checkout on main with the S49 kit commit on top (kit/kit_form.py), its catalogue built
#   OUT_ROOT  a new directory; the packet goes to OUT_ROOT/NAME
#   NAME      the packet's name, S49-packet-b by default
# Then build the notebook (tools/portal/build_notebook.wl) and seal (research/phase2/revisions/claudeM5_seal.py).
set -e
KIT=${1:A}; KMAIN=${2:A}; O=${3:A}; NAME=${4:-S49-packet-b}
HERE=${0:A:h}; S49=${HERE:h}; TEN=${S49:h}; R=${TEN:h:h:h}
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
git -C $KMAIN diff $B HEAD > $P/kit/s49-kit.patch
print "$B" > $P/kit/base.txt
cp $HERE/kit/pr-body.md $P/kit/pr-body.md
cp $O/kitcheck/kit-row-check.json $P/kit/check-row-headlines.json
cp $O/kitcheck/kit-headlines.txt $P/kit/headlines.txt
# The build inputs, for reproduction.
cp $HERE/module_form.py $HERE/revision_form.py $HERE/portal_form.py $HERE/build_portal.sh $HERE/essay-draft.md $HERE/assemble.sh \
   $HERE/kit/kit_form.py $HERE/kit/kit_check.sh $R/research/phase2/revisions/claudeM5_fill_essay.py \
   $R/research/phase2/revisions/claudeM5_seal.py $P/build/
cp $TEN/proposal/{Rule30DiagonalReversal,FullTest}.lean $TEN/proposal/preflight.py $TEN/review/Omission.lean \
   $TEN/review/observe.py $S49/release/revision/{EastSearch,Two,Plateau,Growth,FourLog}.lean \
   $S49/release/revision/kit-row.md $S49/release/revision/combine.py $P/build/sources/
cp $O/portal/closure.out $O/portal/compile.out $P/build/
echo "assembled $P; next: build the notebook, then seal"
