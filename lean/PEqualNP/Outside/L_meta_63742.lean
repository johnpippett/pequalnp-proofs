import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63742

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [0, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.or, [13, 3]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.and, [12, 16]⟩, ⟨GateOp.or, [18, 5]⟩, ⟨GateOp.or, [17, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229539 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63742

theorem PEqualNP.Outside.L_meta_63742 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16229539 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63742.witness, PEqualNP.Outside.L_meta_63742.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63742.witness_represents⟩
