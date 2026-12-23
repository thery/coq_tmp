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
