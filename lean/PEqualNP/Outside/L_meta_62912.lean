import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62912

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [6, 3]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.or, [13, 8]⟩, ⟨GateOp.or, [17, 1]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [19, 16]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789092 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62912

theorem PEqualNP.Outside.L_meta_62912 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10789092 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62912.witness, PEqualNP.Outside.L_meta_62912.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62912.witness_represents⟩
