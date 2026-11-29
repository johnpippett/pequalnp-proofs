import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64640

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [12, 8]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [3, 15]⟩, ⟨GateOp.or, [0, 14]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [17, 12]⟩, ⟨GateOp.and, [19, 11]⟩, ⟨GateOp.or, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299105 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64640

theorem PEqualNP.Outside.L_meta_64640 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299105 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64640.witness, PEqualNP.Outside.L_meta_64640.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64640.witness_represents⟩
