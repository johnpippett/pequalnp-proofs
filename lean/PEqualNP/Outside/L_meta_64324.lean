import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64324

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [10, 5]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [13, 1]⟩, ⟨GateOp.and, [15, 12]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.or, [16, 11]⟩, ⟨GateOp.and, [19, 18]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163938 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64324

theorem PEqualNP.Outside.L_meta_64324 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163938 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64324.witness, PEqualNP.Outside.L_meta_64324.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64324.witness_represents⟩
