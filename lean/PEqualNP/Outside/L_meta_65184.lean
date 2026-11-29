import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_65184

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 4]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [10, 12]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [8, 15]⟩, ⟨GateOp.or, [10, 14]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [17, 2]⟩, ⟨GateOp.or, [20, 14]⟩, ⟨GateOp.and, [19, 13]⟩, ⟨GateOp.or, [22, 21]⟩], 23⟩

theorem witness_gates : PEqualNP.MetaComplexity.Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19442913 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_65184

theorem PEqualNP.Outside.L_meta_65184 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 19442913 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_65184.witness, PEqualNP.Outside.L_meta_65184.witness_gates, by decide, by decide, PEqualNP.Outside.L_meta_65184.witness_represents⟩
