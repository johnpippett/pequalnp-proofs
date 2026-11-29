import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_64308

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.and, [2, 13]⟩, ⟨GateOp.or, [6, 8]⟩, ⟨GateOp.and, [3, 15]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [4, 17]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.or, [12, 14]⟩, ⟨GateOp.or, [20, 16]⟩, ⟨GateOp.or, [21, 18]⟩, ⟨GateOp.or, [22, 19]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162915 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_64308

theorem PEqualNP.Outside.L_meta_64308 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18162915 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_64308.witness, PEqualNP.Outside.L_meta_64308.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_64308.witness_represents⟩
