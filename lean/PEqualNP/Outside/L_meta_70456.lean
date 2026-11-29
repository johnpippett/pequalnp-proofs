import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70456

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.or, [5, 7]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.and, [8, 2]⟩, ⟨GateOp.or, [0, 4]⟩, ⟨GateOp.or, [5, 8]⟩, ⟨GateOp.or, [1, 13]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [11, 15]⟩, ⟨GateOp.and, [16, 14]⟩, ⟨GateOp.and, [16, 6]⟩, ⟨GateOp.or, [17, 18]⟩, ⟨GateOp.or, [12, 20]⟩], 21⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16031975 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70456

theorem PEqualNP.Outside.L_meta_70456 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 16031975 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70456.witness, PEqualNP.Outside.L_meta_70456.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70456.witness_represents⟩
