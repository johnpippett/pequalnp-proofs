import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64862

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [7, 1]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [8, 10]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.or, [3, 5]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [8, 13]⟩, ⟨GateOp.or, [9, 2]⟩, ⟨GateOp.or, [11, 3]⟩, ⟨GateOp.or, [17, 14]⟩, ⟨GateOp.or, [16, 7]⟩, ⟨GateOp.and, [20, 19]⟩, ⟨GateOp.and, [18, 15]⟩, ⟨GateOp.or, [21, 22]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331747 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64862

theorem PEqualNP.Outside.L_meta_64862 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18331747 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64862.witness, PEqualNP.Outside.L_meta_64862.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64862.witness_represents⟩
