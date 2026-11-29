import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74710

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.not, [10]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.not, [4]⟩, ⟨GateOp.and, [17, 6]⟩, ⟨GateOp.and, [4, 14]⟩, ⟨GateOp.or, [11, 19]⟩, ⟨GateOp.or, [18, 10]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [12, 12]⟩, ⟨GateOp.or, [21, 20]⟩, ⟨GateOp.and, [22, 24]⟩], 25⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955375 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_74710

theorem PEqualNP.Outside.L_meta_74710 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 16 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 26955375 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_74710.witness, PEqualNP.Outside.L_meta_74710.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_74710.witness_represents⟩
