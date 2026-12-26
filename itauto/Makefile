# Build with the rocq92-tofix switch: make
all: src/Makefile.rocq
	$(MAKE) -C src -f Makefile.rocq

src/Makefile.rocq: src/_RocqProject
	cd src && rocq makefile -f _RocqProject -o Makefile.rocq

clean: src/Makefile.rocq
	$(MAKE) -C src -f Makefile.rocq clean
	rm -f src/Makefile.rocq src/Makefile.rocq.conf

.PHONY: all clean
