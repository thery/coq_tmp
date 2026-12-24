# NANO: nano's sources (nano-core.elpi, nano.elpi), from meson-nanofaith.
NANO ?= nano

all: Makefile.rocq nanocheck/nano-rocq.elpi
	$(MAKE) -f Makefile.rocq

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

# One Elpi file for the tactic nano (MesonNano.v): Rocq-Elpi does not
# resolve nano's accumulate directives, the files are put together.
nanocheck/nano-rocq.elpi: $(NANO)/nano-core.elpi $(NANO)/nano.elpi nanocheck/tofcheck.elpi
	cat $^ | grep -v '^accumulate ' > $@

# nano-search.elpi, the search alone, is generated from nano.elpi by
# elpi-erase (elpi-tools/erase, branch elpi-erase), which drops the
# certificate (type cert) and the step hook (type stat): `make search`.
# It is committed, so that running nano-search does not need elpi-erase.
ELPI_ERASE ?= elpi-erase
search: $(NANO)/nano-search.elpi
$(NANO)/nano-search.elpi: $(NANO)/nano.elpi $(NANO)/nano-core.elpi
	( echo "% Generated from nano.elpi by \"elpi-erase -erase cert,stat\" (make search):";\
	  echo "% do not edit.  The comments are nano.elpi's: those about the";\
	  echo "% certificate C or Cs refer to the full prover.";\
	  echo "%";\
	  cd $(NANO) && $(ELPI_ERASE) -erase cert,stat nano.elpi 2>/dev/null ) > $@.tmp
	mv $@.tmp $@

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean

.PHONY: all clean search

# Checks on TPTP/ILTP problems, without an unpacked library: the problems
# of the list (and the axiom files they include) are extracted from the
# archive into a temporary directory under _tptp/, removed at the end,
# also on failure (nanobench/with-tptp.sh).
TPTP_TGZ ?= $(HOME)/claudeExp/tptp/tptp-v10.0.1/TPTP-v10.0.1.tgz
ILTP_FO_TGZ ?= $(HOME)/claudeExp/tptp/iltp-fo/ILTP-v1.1.2-firstorder.tar.gz
TPTP_TMP ?= $(CURDIR)/_tptp

# make tptp-check: Rocq (fcheck) checks the certificates of the problems
# nano proves in FCHECK_RESULTS (FO-CHECK.md: 140 problems); one line per
# problem in FCHECK_OUT.
FCHECK_RESULTS ?= nanobench/results/fof64-sample-sched.txt
FCHECK_OUT ?= nanocheck/tptp-check.txt
FCHECK_WORK ?= $(HOME)/claudeExp/tptp/work-fcheck
tptp-check: all
	WORK=$(FCHECK_WORK) sh nanobench/with-tptp.sh $(TPTP_TGZ) $(FCHECK_RESULTS) $(TPTP_TMP) \
	  nanocheck/rocq.sh $(CURDIR)/$(FCHECK_RESULTS) > $(FCHECK_OUT).tmp
	mv $(FCHECK_OUT).tmp $(FCHECK_OUT)
	@echo "$$(grep -c ' ok ' $(FCHECK_OUT)) accepted of $$(wc -l < $(FCHECK_OUT))"

# make tptp-nanoi: nanoi (nanobench/runi.sh, Otten's schedule) on the
# first-order ILTP sample NANOI_LIST; results in NANOI_OUT.
NANOI_LIST ?= nanobench/lists/iltp-fo-sample.list
NANOI_OUT ?= nanobench/results/nanoi-fo-sample.txt
NANOI_WORK ?= $(HOME)/claudeExp/tptp/work-nanoi
tptp-nanoi:
	: > $(NANOI_OUT).tmp
	WORK=$(NANOI_WORK) sh nanobench/with-tptp.sh $(ILTP_FO_TGZ) $(NANOI_LIST) $(TPTP_TMP) \
	  nanobench/runi.sh $(CURDIR)/$(NANOI_LIST) $(CURDIR)/$(NANOI_OUT).tmp
	mv $(NANOI_OUT).tmp $(NANOI_OUT)
	@echo "$$(grep -c ' proved ' $(NANOI_OUT)) proved of $$(wc -l < $(NANOI_OUT))"

# make tptp-ficheck: Rocq (ficheck, MesonFICheck.v) checks the
# first-order certificates of the problems nanoi proves in NANOI_OUT
# (nanobench/rocqfi.sh); one line per problem in FICHECK_OUT.
FICHECK_OUT ?= nanobench/results/nanoi-fo-ficheck.txt
FICHECK_WORK ?= $(HOME)/claudeExp/tptp/work-nanoi-fi
tptp-ficheck: all
	WORK=$(FICHECK_WORK) sh nanobench/with-tptp.sh $(ILTP_FO_TGZ) $(NANOI_OUT) $(TPTP_TMP) \
	  nanobench/rocqfi.sh $(CURDIR)/$(NANOI_OUT) > $(FICHECK_OUT).tmp
	mv $(FICHECK_OUT).tmp $(FICHECK_OUT)
	@echo "$$(grep -c ' ok ' $(FICHECK_OUT)) accepted of $$(wc -l < $(FICHECK_OUT))"

.PHONY: tptp-check tptp-nanoi tptp-ficheck
