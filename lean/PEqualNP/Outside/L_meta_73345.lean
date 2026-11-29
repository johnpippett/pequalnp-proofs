import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_73345

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [9, 14]⟩, ⟨GateOp.or, [13, 15]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.not, [17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624483 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_73345

theorem PEqualNP.Outside.L_meta_73345 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24624483 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_73345.witness, PEqualNP.Outside.L_meta_73345.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_73345.witness_represents⟩
