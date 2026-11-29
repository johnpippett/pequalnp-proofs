import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70387

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [12, 4]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [5, 17]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15965281 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70387

theorem PEqualNP.Outside.L_meta_70387 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15965281 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70387.witness, PEqualNP.Outside.L_meta_70387.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70387.witness_represents⟩
