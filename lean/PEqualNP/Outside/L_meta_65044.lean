import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65044

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [12, 15]⟩, ⟨GateOp.or, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397377 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65044

theorem PEqualNP.Outside.L_meta_65044 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18397377 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65044.witness, PEqualNP.Outside.L_meta_65044.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65044.witness_represents⟩
