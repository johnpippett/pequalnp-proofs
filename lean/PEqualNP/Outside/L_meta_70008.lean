import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70008

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [4, 11]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.or, [10, 12]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [16, 19]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70008

theorem PEqualNP.Outside.L_meta_70008 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9672898 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70008.witness, PEqualNP.Outside.L_meta_70008.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70008.witness_represents⟩
