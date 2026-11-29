import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_75202

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 9]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.or, [9, 4]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.not, [12]⟩, ⟨GateOp.not, [11]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.or, [18, 14]⟩, ⟨GateOp.and, [16, 15]⟩, ⟨GateOp.or, [20, 19]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143973 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_75202

theorem PEqualNP.Outside.L_meta_75202 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 33143973 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_75202.witness, PEqualNP.Outside.L_meta_75202.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_75202.witness_represents⟩
