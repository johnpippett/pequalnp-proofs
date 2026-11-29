import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70279

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [7, 3]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [6, 15]⟩, ⟨GateOp.or, [13, 11]⟩, ⟨GateOp.and, [17, 15]⟩, ⟨GateOp.or, [14, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950752 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70279

theorem PEqualNP.Outside.L_meta_70279 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 12950752 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70279.witness, PEqualNP.Outside.L_meta_70279.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70279.witness_represents⟩
