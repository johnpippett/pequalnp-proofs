import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70371

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [5, 12]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [4, 14]⟩, ⟨GateOp.or, [15, 6]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.and, [12, 16]⟩], 18⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961184 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70371

theorem PEqualNP.Outside.L_meta_70371 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15961184 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70371.witness, PEqualNP.Outside.L_meta_70371.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70371.witness_represents⟩
