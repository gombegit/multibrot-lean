/- Actual linked phase-cycle marking assembly. Finite physical part
towers are inputs (to be supplied by the genuine inverse-component
census), but no compact collapse, ambient motion, marked map, end
bijection, or phase-label calibration is an input.
Reconstructed source draft, fresh validation pending. -/
module
public import GeneralMultibrot.ActualPrimitiveLinkedBaseAssembly
public import GeneralMultibrot.ActualPrimitiveRelativeFamilyBuild
public import GeneralMultibrot.ActualPrimitiveCoherentMarkedParts
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex
open Function hiding extend
open scoped Classical
open GeneralMultibrot GeneralMultibrot.PolynomialCovering
open GeneralMultibrot.ActualPrimitiveMarkedCollapse
open GeneralMultibrot.ActualPrimitiveMarkedRootStage GeneralMultibrot.ActualPrimitiveMarkedHomotopyCalculus
open GeneralMultibrot.ActualPrimitiveCoherentRootStep GeneralMultibrot.ActualPrimitiveCoherentMarkTower
open GeneralMultibrot.ActualPrimitiveFiniteMarkedPartMap GeneralMultibrot.ActualPrimitiveFiniteCollapse
open GeneralMultibrot.ActualPrimitiveLinkedPaths GeneralMultibrot.ActualPrimitiveLinkedBaseAssembly
open GeneralMultibrot.ActualPrimitiveRelativeFamilyBuild GeneralMultibrot.ActualPrimitiveRelativeFiniteCollapse
open GeneralMultibrot.ActualPrimitiveRelativePunctureExtrusion
open GeneralMultibrot.ActualPrimitiveCoherentMarkedParts GeneralMultibrot.ActualPrimitivePuncturedPlaneEnds
open GeneralMultibrot.ActualPrimitiveSmallCorrectionHomotopy
namespace GeneralMultibrot.ActualPrimitiveLinkedMarkedTower
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

def phaseParts {p:ℕ}(K:Fin p→Set ℂ)(hc:∀i,IsCompact (K i))
    (hConn:∀i,IsPreconnected (K i))(hFull:∀i,IsPreconnected (K i)ᶜ)
    (hN:∀i,(K i).Nontrivial)(hD:Pairwise (Disjoint on K)):Parts (⋃i,K i):=
  ⟨p,K,hc,hConn,hFull,hN,hD,by
    ext z;constructor
    · intro hz;obtain ⟨i,hi⟩:=mem_iUnion.1 hz;exact ⟨i.val,i.isLt,hi⟩
    · rintro ⟨i,hi,hz⟩;exact mem_iUnion.2 ⟨⟨i,hi⟩,hz⟩⟩

theorem actual_relative_part_collapse {C:Set ℂ}(P:Parts C):Nonempty (CollapseData P.E):=by
  let x:Fin P.n→ℂ:=fun i=>(P.nonempty i).choose
  obtain ⟨U,F,_,_⟩:=actual_relative_collapse_family P.E (fun _=>univ) x P.compact P.connected
    P.full P.nontriv P.disj (fun _=>isOpen_univ) (fun _=>subset_univ _) (fun i=>(P.nonempty i).choose_spec)
  exact ⟨F.collapseData⟩

/-- Actual center--virtual-cycle exterior marking with exact phase-i
calibration. The true linked hypothesis is for every neighborhood of
the compact critical phase (no connectivity of a punctured parameter
copy is postulated). -/
theorem actual_linked_marked_tower {d p:ℕ}(hd:0<d)(hp:0<p){a c:ℂ}
    (ha:criticalOrbit d a p=0)(D K:Fin p→Set ℂ)
    (hDc:∀i,IsCompact (D i))(hKc:∀i,IsCompact (K i))
    (hDcon:∀i,IsPreconnected (D i))(hKcon:∀i,IsPreconnected (K i))
    (hDf:∀i,IsPreconnected (D i)ᶜ)(hKf:∀i,IsPreconnected (K i)ᶜ)
    (hDn:∀i,(D i).Nontrivial)(hKn:∀i,(K i).Nontrivial)
    (hDd:Pairwise (Disjoint on D))(hKd:Pairwise (Disjoint on K))
    (hDa:∀i:Fin p,criticalOrbit d a i.val∈D i)
    (hKcmark:∀i:Fin p,criticalOrbit d c i.val∈K i)
    (hReturn:criticalOrbit d c p∈K ⟨0,hp⟩)
    (hLinked:∀V:Set ℂ,IsOpen V→K ⟨0,hp⟩⊆V→Linked d p c V a)
    (φ:ℂ≃ₜℂ)(hEqv:∀z ζ:ℂ,ζ^d=1→φ (ζ*z)=ζ*φ z)
    {q:ℂ→ℂ}(hqc:Continuous q)(hφ:∀z,φ z=z+q z)
    {ε:ℝ}(hε:0≤ε)(hε1:ε<1)(hLip:∀z w,‖q z-q w‖≤ε*‖z-w‖)
    (hFix:∀i:Fin p,q (criticalOrbit d c i.val)=0)
    (hFp:IsProperMap (criticalIter d a))(hGp:IsProperMap (criticalIter d c∘φ))
    (hForward:MapsTo (criticalIter d a) (⋃i,D i) (⋃i,D i))
    (hForward':MapsTo (criticalIter d c∘φ) (⋃i,K i) (⋃i,K i))
    (P:PartTower (criticalIter d a) (⋃i,D i))
    (Q:PartTower (criticalIter d c∘φ) (⋃i,K i)):
    ∃M:MarkedParts (criticalIter d a) (criticalIter d c∘φ) (⋃i,D i) (⋃i,K i) P Q,
      (∀i,EndTo (D i) (K i) (M.h 0))∧
      ∃T:Tower d (criticalIter d a) (criticalIter d c∘φ) (⋃i,D i)ᶜ (⋃i,K i)ᶜ,
      (∀t z,z∈lev (criticalIter d a) (⋃i,D i) t→M.h t z=extend (T.H t) z)∧
      (∀t z,z∈lev (criticalIter d c∘φ) (⋃i,K i) t→M.k t z=extend (T.H t).symm z):=by
  let x:Fin p→ℂ:=fun i=>criticalOrbit d a i.val
  let y:Fin p→ℂ:=fun i=>criticalOrbit d c i.val
  obtain ⟨U,A,hU,hA⟩:=actual_relative_collapse_family D (fun _=>univ) x hDc hDcon hDf hDn hDd
    (fun _=>isOpen_univ) (fun _=>subset_univ _) hDa
  obtain ⟨V,B,hV,hB⟩:=actual_relative_collapse_family K (fun _=>univ) y hKc hKcon hKf hKn hKd
    (fun _=>isOpen_univ) (fun _=>subset_univ _) hKcmark
  have hL:=hLinked (V ⟨0,hp⟩) (B.D ⟨0,hp⟩).open_disk (B.D ⟨0,hp⟩).sub
  have hPN:(criticalIter d a)⁻¹'A.coreᶜ⊆A.coreᶜ:=fun z hz hz'=>hz (hForward hz')
  have hGN:(criticalIter d c∘φ)⁻¹'B.coreᶜ⊆B.coreᶜ:=fun z hz hz'=>hz (hForward' hz')
  have hFixed:∀z∈range B.mark,q z=0:=by rintro _ ⟨i,rfl⟩;rw[hB];exact hFix i
  have hφHtp:Htp B.punct B.punct id φ.symm:=
    actual_small_relative_correction_homotopy φ hqc hφ hε hε1 hLip hFixed
  obtain ⟨H,J,hSq,hDeck,hHtp,hBound,hBound',hMark⟩:=actual_linked_base_comparison hd hp ha A B hA hB hReturn hL φ
    (fun ζ z hz=>hEqv z ζ hz) hφHtp hPN hGN
  let X:=A.coreᶜ
  let Y:=B.coreᶜ
  have hX:IsOpen X:=(isClosed_iUnion_of_finite fun i=>(A.D i).compact.isClosed).isOpen_compl
  have hY:IsOpen Y:=(isClosed_iUnion_of_finite fun i=>(B.D i).compact.isClosed).isOpen_compl
  have ha':a∉X:=by
    intro hm
    by_cases he:p=1
    · have ha0:a=0:=by simpa[he,criticalOrbit_one_of_pos hd] using ha
      exact hm (mem_iUnion.2 ⟨⟨0,hp⟩,ha0.symm▸(hDa ⟨0,hp⟩)⟩)
    · exact hm (mem_iUnion.2 ⟨⟨1,by omega⟩,by simpa[criticalOrbit_one_of_pos hd] using hDa ⟨1,by omega⟩⟩)
  have hc':c∉Y:=by
    intro hm
    by_cases he:p=1
    · exact hm (mem_iUnion.2 ⟨⟨0,hp⟩,by simpa[he,criticalOrbit_one_of_pos hd] using hReturn⟩)
    · exact hm (mem_iUnion.2 ⟨⟨1,by omega⟩,by simpa[criticalOrbit_one_of_pos hd] using hKcmark ⟨1,by omega⟩⟩)
  let Adj:Adjacent d (criticalIter d a) (criticalIter d c∘φ) X Y 0:=
    ⟨H,J,hSq,hDeck,htp_symm hHtp⟩
  obtain ⟨T,hT0⟩:=actual_coherent_mark_tower hd φ hEqv hX hY ha' hc' hPN hGN Adj
  have h0:BoundedOn (extend (T.H 0)) X:=hT0.symm▸hBound
  have h0':BoundedOn (extend (T.H 0).symm) Y:=hT0.symm▸hBound'
  let cP(t:ℕ):CollapseData (P.P t).E:=(actual_relative_part_collapse (P.P t)).some
  let cQ(t:ℕ):CollapseData (Q.P t).E:=(actual_relative_part_collapse (Q.P t)).some
  obtain ⟨M,hM,hM'⟩:=actual_marked_parts_of_coherent hFp hGp P Q cP cQ T h0 h0'
  refine ⟨M,?_,T,hM,hM'⟩
  intro i
  have he:EqOn (extend H) (M.h 0) (⋃i,D i)ᶜ:=by
    intro z hz
    have hm:=hM 0 z hz
    rw[hT0] at hm
    exact hm.symm
  exact actual_end_congr_parts (phaseParts D hDc hDcon hDf hDn hDd) i (hMark i) he

end GeneralMultibrot.ActualPrimitiveLinkedMarkedTower
