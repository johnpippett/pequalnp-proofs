import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_63880

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [7, 10]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [8, 10]⟩, ⟨GateOp.or, [2, 16]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.and, [17, 18]⟩, ⟨GateOp.or, [19, 15]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079361 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_63880

theorem PEqualNP.Outside.L_meta_63880 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17079361 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_63880.witness, PEqualNP.Outside.L_meta_63880.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_63880.witness_represents⟩
