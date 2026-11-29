import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64330

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [14, 10]⟩, ⟨GateOp.or, [13, 9]⟩, ⟨GateOp.and, [16, 17]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [19, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163942 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64330

theorem PEqualNP.Outside.L_meta_64330 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163942 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64330.witness, PEqualNP.Outside.L_meta_64330.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64330.witness_represents⟩
