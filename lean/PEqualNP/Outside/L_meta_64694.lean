import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64694

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [4, 6]⟩, ⟨GateOp.or, [5, 1]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [3, 13]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [7, 5]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [5, 1]⟩, ⟨GateOp.and, [17, 11]⟩, ⟨GateOp.or, [18, 15]⟩, ⟨GateOp.or, [14, 16]⟩, ⟨GateOp.and, [21, 20]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18322530 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64694

theorem PEqualNP.Outside.L_meta_64694 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18322530 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64694.witness, PEqualNP.Outside.L_meta_64694.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64694.witness_represents⟩
