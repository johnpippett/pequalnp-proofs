import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65404

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [6, 0]⟩, ⟨GateOp.and, [4, 9]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [17, 5]⟩, ⟨GateOp.or, [15, 12]⟩, ⟨GateOp.or, [16, 18]⟩, ⟨GateOp.and, [20, 19]⟩], 21⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290788 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65404

theorem PEqualNP.Outside.L_meta_65404 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20290788 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65404.witness, PEqualNP.Outside.L_meta_65404.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65404.witness_represents⟩
