import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71904

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [10, 9]⟩, ⟨GateOp.or, [6, 2]⟩, ⟨GateOp.and, [14, 12]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.or, [13, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560993 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71904

theorem PEqualNP.Outside.L_meta_71904 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20560993 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71904.witness, PEqualNP.Outside.L_meta_71904.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71904.witness_represents⟩
