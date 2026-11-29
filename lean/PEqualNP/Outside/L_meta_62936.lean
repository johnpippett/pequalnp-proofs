import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_62936

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [10, 2]⟩, ⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [13, 10]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.and, [11, 12]⟩, ⟨GateOp.or, [0, 8]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.or, [17, 16]⟩, ⟨GateOp.and, [18, 19]⟩], 20⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790151 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_62936

theorem PEqualNP.Outside.L_meta_62936 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 10790151 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_62936.witness, PEqualNP.Outside.L_meta_62936.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_62936.witness_represents⟩
