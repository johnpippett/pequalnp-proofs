import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70375

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.and, [8, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [0, 7]⟩, ⟨GateOp.or, [2, 12]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [14, 5]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [11, 17]⟩, ⟨GateOp.or, [18, 10]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [20, 19]⟩, ⟨GateOp.or, [21, 20]⟩], 22⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15962209 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70375

theorem PEqualNP.Outside.L_meta_70375 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15962209 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70375.witness, PEqualNP.Outside.L_meta_70375.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70375.witness_represents⟩
