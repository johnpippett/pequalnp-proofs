import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64342

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 2]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [9, 3]⟩, ⟨GateOp.or, [16, 14]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [15, 17]⟩, ⟨GateOp.and, [18, 20]⟩, ⟨GateOp.or, [19, 21]⟩], 22⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193473 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64342

theorem PEqualNP.Outside.L_meta_64342 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18193473 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64342.witness, PEqualNP.Outside.L_meta_64342.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64342.witness_represents⟩
