/- Source-only corrected-map Borel reconstruction; actual pseudo dynamics, finite contacts and literal certified walks. Not kernel checked. -/
module
public import GeneralMultibrot.ActualPrimitivePseudoRetainedRawAlignment
public import GeneralMultibrot.ActualPrimitiveRawBridgeChain
@[expose] public section
noncomputable section
open Set Filter Topology Complex Function MeasureTheory
open scoped Classical unitInterval
open GeneralMultibrot GeneralMultibrot.CanonicalIdeal GeneralMultibrot.CanonicalQuadCore GeneralMultibrot.CanonicalCoreArea
open GeneralMultibrot.ActualPrimitivePseudoMarkedTower GeneralMultibrot.ActualPrimitivePseudoMarkedTower.PseudoMarked GeneralMultibrot.PrimitiveActualLowSystem
open GeneralMultibrot.ActualPrimitivePseudoPreparedSource GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface
open GeneralMultibrot.ActualPrimitivePhysicalGapPaths GeneralMultibrot.PrimitiveQuantitative
open GeneralMultibrot.PrimitiveProperHomotopyTails GeneralMultibrot.RouteArcCount
open GeneralMultibrot.ActualPrimitivePseudoBorelRawGaps GeneralMultibrot.ActualPrimitivePseudoRawGapEnds
open GeneralMultibrot.ActualPrimitivePseudoFullContactStrata GeneralMultibrot.PrimitiveBorelOpenContactTimes
open GeneralMultibrot.ActualPrimitivePseudoGoodLeaves GeneralMultibrot.ActualPrimitivePseudoContactExterior
open GeneralMultibrot.ActualPrimitivePseudoRawClassBorel GeneralMultibrot.ActualPrimitiveRetainedPhysicalWalk
open GeneralMultibrot.ActualPrimitivePseudoRetainedRawAlignment GeneralMultibrot.ActualFiniteContactWalk
open GeneralMultibrot.ActualPrimitiveCertifiedPhysicalWalk GeneralMultibrot.RouteOrder
open GeneralMultibrot.ActualPrimitivePseudoSourceContact GeneralMultibrot.ActualPrimitivePseudoMeasuredSource
open GeneralMultibrot.ActualPrimitivePseudoThinFactorSurface GeneralMultibrot.ActualPrimitiveNormalizedLeaf
namespace GeneralMultibrot.ActualPrimitivePseudoEarlyRawExhaustion
set_option maxHeartbeats 4200000
set_option Elab.async false
variable {d p τ:ℕ}[NeZero p]{c:ℂ}{φ:ℂ≃ₜℂ}{hd:2≤d}{U:Set ℂ}{K:Fin p→Set ℂ}{C:PhysicalHoles U K}
variable {P:Option (Fin p)→ℂ→ℂ}{h:Option (Fin p)→ℝ}{H:Sys (physicalDomain U K) (physicalF U K) P h}
variable {m:ℕ}{a:Fin m→Arc P h}{D:MeasuredCanonicalFamily H a}
variable {κ Λ w Wout Cerr:ℝ}{A:Arcs p κ w Wout Cerr}{b:A.Arc→Arc P h}
variable {hneq:∀α β,α≠β→¬(b α).Eqv (b β)}
variable (Q:PseudoPrepared (τ:=τ) (c:=c) (φ:=φ) (Λ:=Λ) hd C H D A b hneq)
local instance : MeasurableSpace Q.W.data.Leaf:=Q.W.data.mLeaf
local notation "Leaf"=>Q.W.data.Leaf
local notation "F₀"=>(criticalIter d c∘φ)^[τ*p]
local notation "Yₙ"=>sourceExterior Q
local notation "Uₙ"=>F₀ ⁻¹' U
local notation "Kₙ" => (fun j : Fin Q.q₀ => closure (Subtype.val (Q.e j)))
local notation "W"=>Q.W.data.W

theorem actual_arch_isle_outside (e:Option (Fin Q.q₀)):Q.W.A.isle e⊆Yₙᶜ:=by
  rw [Q.W.hA]
  exact endBoundary_outside e

theorem actual_exterior_closure_off_intr (e:Option (Fin Q.q₀)):
    closure Yₙ⊆(Q.W.A.intr e)ᶜ:=by
  apply closure_minimal _ (Q.W.A.io e).isClosed_compl
  intro z hz he
  exact actual_arch_isle_outside Q e (Q.W.A.sub e he) hz

theorem actual_true_raw_endpoint_arch_boundary (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ)
    {s t:ℝ}(hL:s≤sortedTime Q k ℓ)(hR:sortedTime Q (k+1) ℓ≤t):
    sortedTime Q k ℓ∈boundaryContacts Q.W.A (Q.W.data.g ℓ) s t∧
    sortedTime Q (k+1) ℓ∈boundaryContacts Q.W.A (Q.W.data.g ℓ) s t:=by
  have hk1:=actual_raw_rank_valid Q k ℓ hk
  have hk0:k<(fullHeights (Contact Q) (actual_cell_contact_finite Q) (Q.W.coord ℓ)).card:=by omega
  have h0:rawPath Q k ℓ hk 0=Q.W.data.g ℓ (sortedTime Q k ℓ):=by simp [rawPath]
  have h1:rawPath Q k ℓ hk 1=Q.W.data.g ℓ (sortedTime Q (k+1) ℓ):=by simp [rawPath]
  have hE0:=actual_end_at Q k ℓ hk0
  have hE1:=actual_end_at Q (k+1) ℓ hk1
  have hA0:Q.W.data.g ℓ (sortedTime Q k ℓ)∈Q.W.A.isle (endAt Q k ℓ):=by rw [Q.W.hA];exact hE0
  have hA1:Q.W.data.g ℓ (sortedTime Q (k+1) ℓ)∈Q.W.A.isle (endAt Q (k+1) ℓ):=by rw [Q.W.hA];exact hE1
  obtain ⟨hF0,hF1⟩:=actual_complete_gap_endpoint_frontier Q (rawPath Q k ℓ hk) (actual_raw_path_free Q k ℓ hk)
    (h0.symm ▸ actual_arch_isle_outside Q _ hA0) (h1.symm ▸ actual_arch_isle_outside Q _ hA1)
  rw [h0] at hF0;rw [h1] at hF1
  exact ⟨⟨⟨hL,hk.2.1.le.trans hR⟩,_,hA0,actual_exterior_closure_off_intr Q _ (frontier_subset_closure hF0)⟩,
    ⟨⟨hL.trans hk.2.1.le,hR⟩,_,hA1,actual_exterior_closure_off_intr Q _ (frontier_subset_closure hF1)⟩⟩

theorem actual_early_raw_exhausted (k:ℕ)(ℓ:Leaf)(hk:rawFree Q k ℓ)(hn:¬rawTriv Q k ℓ)
    (hEarly:sortedTime Q (k+1) ℓ≤(W ℓ).right ⟨(W ℓ).n-1,by have:=(W ℓ).pos;omega⟩):
    ∃j:Fin ((W ℓ).n),sortedTime Q k ℓ=(W ℓ).left j∧sortedTime Q (k+1) ℓ=(W ℓ).right j:=by
  let T:=Q.W.cert ℓ
  have hSame:T.W=W ℓ:=Q.W.same ℓ
  let last:Fin T.W.n:=⟨T.W.n-1,by have:=T.W.pos;omega⟩
  have hEarly':sortedTime Q (k+1) ℓ≤T.W.right last:=by
    have hE:=congrArg (fun V=>V.right ⟨V.n-1,by have:=V.pos;omega⟩) hSame
    exact hEarly.trans_eq hE.symm
  have hEarlyT:sortedTime Q (k+1) ℓ≤T.t (T.ix last+1):=by rw [←T.right last];exact hEarly'
  have hs:0<sortedTime Q k ℓ:=hk.1
  have ht:sortedTime Q (k+1) ℓ<1:=hk.2.2.1
  have hab:=hk.2.1
  have hL:T.t 0≤sortedTime Q k ℓ:=by
    by_contra! hlt
    let u:ℝ:=(sortedTime Q k ℓ+min (T.t 0) (sortedTime Q (k+1) ℓ))/2
    have hu:sortedTime Q k ℓ<u∧u<sortedTime Q (k+1) ℓ:=by
      have hM:sortedTime Q k ℓ<min (T.t 0) (sortedTime Q (k+1) ℓ):=lt_min hlt hab
      constructor <;> dsimp [u] <;> linarith [min_le_right (T.t 0) (sortedTime Q (k+1) ℓ)]
    have hU:u∈Ioo (0:ℝ) 1:=⟨hs.trans hu.1,hu.2.trans ht⟩
    have huT:u≤T.t 0:=by dsimp [u];linarith [min_le_left (T.t 0) (sortedTime Q (k+1) ℓ)]
    exact actual_arch_isle_outside Q _ (T.startTail ⟨u,hU⟩ huT) (actual_raw_gap_exterior Q k ℓ hk u hu)
  have hR:sortedTime Q (k+1) ℓ≤T.t T.N:=
    hEarlyT.trans (T.ordered.monotoneOn (show (T.ix last:ℕ)+1≤T.N from (T.ix last).isLt)
      (show T.N≤T.N from le_rfl) (show (T.ix last:ℕ)+1≤T.N from (T.ix last).isLt))
  obtain ⟨hBC0,hBC1⟩:=actual_true_raw_endpoint_arch_boundary Q k ℓ hk hL hR
  obtain ⟨i,hi,hei⟩:=T.exhaustRaw _ hBC0
  obtain ⟨j,hj,hej⟩:=T.exhaustRaw _ hBC1
  have hij:i<j:=by
    by_contra! hle
    have he:=T.ordered.monotoneOn hj hi hle
    rw [hei,hej] at he
    exact hab.not_ge he
  have he:j=i+1:=by
    by_contra hne
    have hM:i+1<j:=by omega
    have hM1:i+1≤T.N:=by omega
    have hLo:sortedTime Q k ℓ<T.t (i+1):=hei ▸ T.ordered hi hM1 (by omega)
    have hHi:T.t (i+1)<sortedTime Q (k+1) ℓ:=hej ▸ T.ordered hM1 hj hM
    exact actual_arch_isle_outside Q _ (T.contact _ hM1)
      (actual_raw_gap_exterior Q k ℓ hk _ ⟨hLo,hHi⟩)
  have hiN:i<T.N:=hij.trans_le hj
  have hOrder:i≤(T.ix last:ℕ):=by
    by_contra! hGreater
    have hLt:T.t ((T.ix last:ℕ)+1)<T.t (i+1):=T.ordered
      (show (T.ix last:ℕ)+1≤T.N from (T.ix last).isLt)
      (show i+1≤T.N from hiN) (by omega)
    rw [←he,hej] at hLt
    exact hLt.not_ge hEarlyT
  let i₀:Fin T.N:=⟨i,hiN⟩
  have hSel:i₀∈range T.ix:=by
    by_contra hnSel
    have hlt:(i₀:ℕ)<(T.ix last:ℕ):=lt_of_le_of_ne hOrder (fun h=>hnSel ⟨last,Fin.ext h.symm⟩)
    have hSkip:MapsTo (Q.W.data.g ℓ) (Icc (T.t i) (T.t (i+1))) (Q.W.A.isle (T.label i))∨
      ∃γ:C(unitInterval,ℂ),(∀u:unitInterval,γ u=Q.W.data.g ℓ (T.t i+(u:ℝ)*(T.t (i+1)-T.t i)))∧
        ∃hγ:∀u:unitInterval,u≠0→u≠1→γ u∈Yₙ,
          γ 0∈endBoundary Uₙ Kₙ (T.label i)∧γ 1∈endBoundary Uₙ Kₙ (T.label (i+1))∧
          IsProperMap (gapPath γ hγ)∧PTriv (gapPath γ hγ):=(T.skipped i₀ hlt hnSel).2
    have heNext:T.t (i+1)=sortedTime Q (k+1) ℓ:=he ▸ hej
    rcases hSkip with hI|⟨γ,hγeq,hγ,_,_,_,hTriv⟩
    · let u:ℝ:=(sortedTime Q k ℓ+sortedTime Q (k+1) ℓ)/2
      have hu:u∈Ioo (sortedTime Q k ℓ) (sortedTime Q (k+1) ℓ):=by dsimp [u];constructor <;> linarith
      have hU:u∈Icc (T.t i) (T.t (i+1)):=by rw [hei,heNext];exact ⟨hu.1.le,hu.2.le⟩
      exact actual_arch_isle_outside Q _ (hI hU) (actual_raw_gap_exterior Q k ℓ hk u hu)
    · have hEq:rawPath Q k ℓ hk=γ:=by
        apply ContinuousMap.ext
        intro u
        rw [hγeq,hei,heNext]
        rfl
      have hE:properGap Q k ℓ hk=gapPath γ hγ:=by
        funext u;apply Subtype.ext
        change rawPath Q k ℓ hk (toClosed u)=γ (toClosed u)
        rw [hEq]
      exact hn ((actual_raw_triv_iff Q k ℓ hk).2 (hE.symm ▸ hTriv))
  obtain ⟨v,hv⟩:=hSel
  have hV:T.W.left v=sortedTime Q k ℓ∧T.W.right v=sortedTime Q (k+1) ℓ:=by
    rw [T.left v,T.right v,hv]
    exact ⟨hei,he ▸ hej⟩
  have hExist:∃v:Fin T.W.n,sortedTime Q k ℓ=T.W.left v∧sortedTime Q (k+1) ℓ=T.W.right v:=⟨v,hV.1.symm,hV.2.symm⟩
  exact Eq.mp (congrArg (fun V=>∃v:Fin V.n,sortedTime Q k ℓ=V.left v∧sortedTime Q (k+1) ℓ=V.right v) hSame) hExist
end GeneralMultibrot.ActualPrimitivePseudoEarlyRawExhaustion
