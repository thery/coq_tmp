all: Makefile.rocq
	$(MAKE) -f Makefile.rocq

Makefile.rocq: _RocqProject
	rocq makefile -f _RocqProject -o Makefile.rocq

clean: Makefile.rocq
	$(MAKE) -f Makefile.rocq clean

.PHONY: all clean
