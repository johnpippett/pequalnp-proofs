import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_71770

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 8]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.and, [2, 10]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.not, [15]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 14]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495655 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_71770

theorem PEqualNP.Outside.L_meta_71770 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20495655 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_71770.witness, PEqualNP.Outside.L_meta_71770.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_71770.witness_represents⟩
