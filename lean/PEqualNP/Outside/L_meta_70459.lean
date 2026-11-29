import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70459

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [2, 4]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [10, 13]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [3, 12]⟩, ⟨GateOp.or, [10, 13]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16032992 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70459

theorem PEqualNP.Outside.L_meta_70459 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16032992 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70459.witness, PEqualNP.Outside.L_meta_70459.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70459.witness_represents⟩
