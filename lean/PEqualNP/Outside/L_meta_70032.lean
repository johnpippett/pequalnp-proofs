import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_70032

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.not, [0]⟩, ⟨GateOp.and, [8, 4]⟩, ⟨GateOp.and, [11, 5]⟩, ⟨GateOp.not, [7]⟩, ⟨GateOp.and, [7, 12]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [17, 10]⟩, ⟨GateOp.or, [16, 18]⟩], 19⟩

theorem witness_fanin2 : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

theorem witness_represents : PEqualNP.Represents.Represents
    (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673958 (5 * i.val + j.val)) witness := by
  decide

end PEqualNP.Outside.L_meta_70032

theorem PEqualNP.Outside.L_meta_70032 : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673958 (5 * i.val + j.val)) C :=
  ⟨PEqualNP.Outside.L_meta_70032.witness, PEqualNP.Outside.L_meta_70032.witness_fanin2, by decide, by decide, PEqualNP.Outside.L_meta_70032.witness_represents⟩
