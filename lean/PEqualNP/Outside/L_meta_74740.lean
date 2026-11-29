import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74740

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.or, [8, 2]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [13, 11]⟩, ⟨GateOp.or, [3, 14]⟩, ⟨GateOp.or, [5, 15]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.not, [17]⟩, ⟨GateOp.or, [12, 16]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.or, [0, 20]⟩, ⟨GateOp.and, [18, 19]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983715 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74740

theorem PEqualNP.Outside.L_meta_74740 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26983715 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74740.witness, PEqualNP.Outside.L_meta_74740.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74740.witness_represents⟩
