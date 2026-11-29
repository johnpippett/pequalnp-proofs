import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71814

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [9, 4]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 11]⟩, ⟨GateOp.and, [3, 9]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [5, 10]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.and, [17, 12]⟩, ⟨GateOp.or, [13, 16]⟩, ⟨GateOp.or, [19, 18]⟩], 20⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495843 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71814

theorem PEqualNP.Outside.L_meta_71814 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495843 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71814.witness, PEqualNP.Outside.L_meta_71814.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71814.witness_represents⟩
