import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64424

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [5, 1]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.and, [4, 12]⟩, ⟨GateOp.or, [8, 7]⟩, ⟨GateOp.and, [3, 16]⟩, ⟨GateOp.and, [2, 14]⟩, ⟨GateOp.or, [6, 13]⟩, ⟨GateOp.and, [11, 19]⟩, ⟨GateOp.or, [18, 17]⟩, ⟨GateOp.or, [15, 20]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229478 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64424

theorem PEqualNP.Outside.L_meta_64424 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18229478 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64424.witness, PEqualNP.Outside.L_meta_64424.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64424.witness_represents⟩
