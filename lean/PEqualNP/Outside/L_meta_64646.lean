import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64646

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [11, 5]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [1, 8]⟩, ⟨GateOp.or, [12, 9]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [15, 1]⟩, ⟨GateOp.or, [17, 0]⟩, ⟨GateOp.and, [14, 5]⟩, ⟨GateOp.or, [16, 13]⟩, ⟨GateOp.and, [18, 20]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299110 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64646

theorem PEqualNP.Outside.L_meta_64646 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18299110 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64646.witness, PEqualNP.Outside.L_meta_64646.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64646.witness_represents⟩
