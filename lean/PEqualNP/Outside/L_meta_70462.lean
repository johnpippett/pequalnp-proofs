import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70462

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [10, 4]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.and, [8, 14]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [16, 5]⟩, ⟨GateOp.or, [18, 17]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16032995 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70462

theorem PEqualNP.Outside.L_meta_70462 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16032995 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70462.witness, PEqualNP.Outside.L_meta_70462.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70462.witness_represents⟩
