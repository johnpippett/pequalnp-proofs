import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64262

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [4, 15]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [19, 16]⟩, ⟨GateOp.or, [20, 17]⟩, ⟨GateOp.or, [21, 18]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160801 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64262

theorem PEqualNP.Outside.L_meta_64262 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18160801 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64262.witness, PEqualNP.Outside.L_meta_64262.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64262.witness_represents⟩
