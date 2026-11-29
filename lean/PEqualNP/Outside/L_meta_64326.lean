import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64326

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 9]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [10, 4]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [5, 14]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [6, 15]⟩, ⟨GateOp.and, [17, 11]⟩, ⟨GateOp.and, [16, 12]⟩, ⟨GateOp.or, [18, 19]⟩, ⟨GateOp.or, [20, 13]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163939 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64326

theorem PEqualNP.Outside.L_meta_64326 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18163939 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64326.witness, PEqualNP.Outside.L_meta_64326.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64326.witness_represents⟩
