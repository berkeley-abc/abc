SRC += src/base/sn/snCom.c src/base/sn/snGia.c src/base/sn/snRead.c src/base/sn/snRetime.c src/base/sn/snSec.c
SRC += src/base/sn/snAigCost.c

# Also rebuild the context-aware blaster when automatic dependencies are disabled.
src/base/sn/snGia.o: $(ABCSRC)/src/base/sn/snBlast2.h
