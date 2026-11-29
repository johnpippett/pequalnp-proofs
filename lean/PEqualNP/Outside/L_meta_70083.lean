import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70083

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [10, 6]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [5, 12]⟩, ⟨GateOp.and, [2, 5]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [16, 4]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.and, [16, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739462 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70083

theorem PEqualNP.Outside.L_meta_70083 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9739462 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70083.witness, PEqualNP.Outside.L_meta_70083.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70083.witness_represents⟩
