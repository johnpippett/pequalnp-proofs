import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64394

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [8, 6]⟩, ⟨GateOp.or, [0, 10]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [13, 5]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [18, 16]⟩, ⟨GateOp.or, [19, 17]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193639 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64394

theorem PEqualNP.Outside.L_meta_64394 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193639 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64394.witness, PEqualNP.Outside.L_meta_64394.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64394.witness_represents⟩
