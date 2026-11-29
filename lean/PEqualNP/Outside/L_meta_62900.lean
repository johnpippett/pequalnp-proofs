import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62900

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [10, 7]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [8, 16]⟩, ⟨GateOp.and, [15, 17]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788068 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62900

theorem PEqualNP.Outside.L_meta_62900 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10788068 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62900.witness, PEqualNP.Outside.L_meta_62900.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62900.witness_represents⟩
