import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70110

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.or, [8, 11]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.and, [19, 18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787873 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70110

theorem PEqualNP.Outside.L_meta_70110 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10787873 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70110.witness, PEqualNP.Outside.L_meta_70110.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70110.witness_represents⟩
