# Flow loop reduction to local entry marker obligations

Actual source pinned at 84c6080f04d369d0fe23b7a35df74a371939c9ca.

The recursive sequence and mapping loops are now both reduced in Lean to
four one-entry obligations (SeqEntries and MapEntries). A Site is an actual
typed flow collection entry immediately after an opener or comma; a
different collection's comma is not treated as a sequence entry. The
checked parser floor and typed replay preserve the complete enclosing
stack across each recursive call, not just the numeric depth.

seq_closer and map_closer induct over actual loop execution and sufficient
fuel; any_of_entries composes those local premises into the previously
remaining AnyCloser proposition. Together with closers_of_any this would
pay FlowClosers. The four marker-entry premises have not yet been proved.
This reduction introduces no new axioms and no runtime/library edits.
