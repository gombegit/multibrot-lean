/- Actual SideMetrics from calibrated finite tower charts and
prescribed physical paths. The universal covers are selected
once per true coarse piece and based at the common rim. -/
module
public import GeneralMultibrot.ActualB13LiteralCoarseMetricBlockAssembly
public import GeneralMultibrot.ActualB13LiteralCoarseLastPathAssembly
public import GeneralMultibrot.ActualB13SideBddUniversalBase
public import GeneralMultibrot.ActualB13CalibratedSideGeometricFields
@[expose] public section
noncomputable section
open Set Metric Topology Complex Function
open GeneralMultibrot GeneralMultibrot.ActualPhaseABoundedMetricTower
open GeneralMultibrot.ActualPhaseAB10 GeneralMultibrot.ActualPhaseANestedRefinement
open GeneralMultibrot.ActualCircleEnergySeparation GeneralMultibrot.ActualPrimitiveRoundHost
open GeneralMultibrot.ActualB13LandedPathClass GeneralMultibrot.ActualB10BoundedPathClass
open GeneralMultibrot.UnboundedCuspTheory
namespace GeneralMultibrot.ActualNormalizedFilledEnd
set_option maxHeartbeats 9000000

theorem actual_side_metrics_from_physical_finite_charts
    {d:ℕ}{hd:2≤d}{c:ℂ}{b:ℕ}{B:ℝ}(T:Tower hd c b B)
    (l:ℕ)(χ:∀n,Fin (T.p n)→ℂ≃ₜℂ)
    {r Λ R c₁ C δ:ℝ}(hr:1<r)(hΛ:0<Λ)
    (β:∀n:ℕ,Fin (T.p n)→NoWanderingDomains.BeltramiCoeff)
    (hQC:∀n i,NoWanderingDomains.IsQCAnalytic (χ n i) (β n i))
    (hZero:∀n i,χ n i (orbitMark T n i)=0)
    (hHol:∀n i,DifferentiableOn ℂ (χ n i) {z|1/r<Λ*‖χ n i z‖∧‖χ n i z‖<r})
    (hSib:∀n (i j:Fin (T.p n)),i≠j→∀z,‖χ n i z‖<r → r≤‖χ n j z‖)
    (hNest:∀n v z,‖χ (n+l) v z‖<r→Λ*‖χ n (T.residue n l v 0) z‖≤1/r)
    (hOrb:∀n k,Λ*‖χ n (actualTowerIndex T n k) (criticalOrbit d c (k+1))‖≤1/r)
    (hRoot:∀i:Fin (T.p 0),∀z,‖χ 0 i z‖<r→ greenPotential d c z<δ)
    (hPos:∀n v,0<c₁*Metric.diam (T.K (n+1) v))
    (hρSib:∀n (i j:Fin (T.p (n+1))),i≠j→∀z,
      ‖z-orbitMark T (n+1) i‖<r*(c₁*Metric.diam (T.K (n+1) i))→
      r*(c₁*Metric.diam (T.K (n+1) j))≤‖z-orbitMark T (n+1) j‖)
    (hρNest:∀n i j z,
      ‖z-orbitMark T (n+1) (T.child n i j)‖<r*(c₁*Metric.diam (T.K (n+1) (T.child n i j)))→
      Λ*‖χ n i z‖≤1/r)
    (hSize:∀n (i:Fin (T.p n)),∃x:ℂ,∃D:ℝ,0<D∧
      (∀z,Λ*‖χ n i z‖<r→‖z-x‖<R*D)∧D/R≤Metric.diam {z:ℂ|Λ*‖χ n i z‖=1}∧
      (∀v:Fin (T.p (n+l)),T.residue n l v 0=i→D/R≤Metric.diam {z:ℂ|‖χ (n+l) v z‖=1})∧
      ∀j:Fin (T.q n),D/R≤c₁*Metric.diam (T.K (n+1) (T.child n i j)))
    (τ σ:ℕ→ℕ→ℝ→ℂ)
    (hτ:∀j k,k<T.p (l*(j+1)+1)→
      let i:=k%T.p (l*j)
      let v:=k%T.p (l*(j+1))
      let O:=actualSideChartChildPiece T.p l (actualCoarseχ T χ l) r Λ j i
      FullPath O ((actualCoarseχ T χ l j i).symm (1/(Λ:ℂ)))
        ((actualCoarseχ T χ l (j+1) v).symm 1) (τ j k)∧Bp O C (τ j k))
    (hσ:∀j k,k<T.p (l*j+1)→
      let i:=k%T.p (l*j)
      let O:=actualSideChartLastPiece d c T.p l (actualCoarseχ T χ l) (actualCoarseρ T c₁ l) r Λ j i
      FullPath O ((actualCoarseχ T χ l j i).symm (1/(Λ:ℂ)))
        (actualSideMark d c k+(actualCoarseρ T c₁ l j k:ℂ)) (σ j k)∧Bp O C (σ j k)):
    ∃M:ActualSideMetrics hd c T.p l r Λ R C δ,
      M.χ=actualCoarseχ T χ l∧M.ρ=actualCoarseρ T c₁ l∧M.τ=τ∧M.σ=σ:=by
  classical
  let X:=actualCoarseχ T χ l
  let ρ:=actualCoarseρ T c₁ l
  have hN:∀j k,k<T.p (l*(j+1))→∀z,‖X (j+1) k z‖<r→
      Λ*‖X j (k%T.p (l*j)) z‖≤1/r:=by
    intro j k hk z hz
    have he:l*(j+1)=l*j+l:=Nat.mul_succ l j
    let v:Fin (T.p (l*j+l)):=⟨k,he ▸ hk⟩
    have hV:=hNest (l*j) v z
    have hA:T.residue (l*j) l v 0=actualTowerIndex T (l*j) (k%T.p (l*j)):=Fin.ext
      (by simp only[Tower.residue,actualTowerIndex,Nat.add_zero,Nat.mod_mod,v])
    rw[hA] at hV
    dsimp only [X,actualCoarseχ] at hz
    rw [he,show actualTowerIndex T (l*j+l) k = v from Fin.ext (Nat.mod_eq_of_lt v.isLt)] at hz
    exact hV hz
  have hρN:∀j k,k<T.p (l*j+1)→∀z,‖z-actualSideMark d c k‖<r*ρ j k→
      Λ*‖X j (k%T.p (l*j)) z‖≤1/r:=by
    intro j k hk z hz
    let v:Fin (T.p (l*j+1)):=⟨k,hk⟩
    let a:=actualChildOrdinal T (l*j) v
    let i:=actualChildParent T (l*j) v
    have hv:T.child (l*j) i a=v:=actualChildParentOrdinal _ _ _
    have h:=hρNest (l*j) i a z
    rw[hv] at h
    dsimp only [X,actualCoarseχ]
    rw [show actualTowerIndex T (l*j) (k%T.p (l*j)) = i from Fin.ext (Nat.mod_mod _ _)]
    exact h (by simpa only[ρ,actualCoarseρ,actualTowerIndex,Nat.mod_eq_of_lt hk,actualSideMark,orbitMark,v] using! hz)
  have hρP:∀j k,k<T.p (l*j+1)→0<ρ j k:=by intro j k hk;exact hPos _ _
  let M:ActualSideMetrics hd c T.p l r Λ R C δ:={
    χ:=X
    ρ:=ρ
    τ:=τ
    σ:=σ
    qc:=by
      intro j i hi
      exact ⟨⟨β _ _,hQC _ _⟩,NoWanderingDomains.SensePreserving.of_orientationPreservingHomeo (hQC _ _).1⟩
    hol:=fun j i hi=>hHol _ _
    zero:=by
      intro j i hi
      simpa only[X,actualCoarseχ,actualTowerIndex,Nat.mod_eq_of_lt hi,orbitMark,actualSideMark] using!
        hZero (l*j) ⟨i,hi⟩
    sib:=by
      intro j i hi i' hi' he z hz
      apply hSib (l*j) (actualTowerIndex T (l*j) i) (actualTowerIndex T (l*j) i') _ z hz
      exact fun h=>he (by simpa only[actualTowerIndex,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hi'] using congrArg Fin.val h)
    nest:=hN
    orb:=by
      intro j k
      simpa only[X,actualCoarseχ,actualTowerIndex,Nat.mod_mod,actualSideMark] using hOrb (l*j) k
    root:=by
      intro i hi z hz
      exact hRoot ⟨i,hi⟩ z (by simpa only[X,actualCoarseχ,Nat.mul_zero,actualTowerIndex,Nat.mod_eq_of_lt hi] using hz)
    ρ_pos:=hρP
    ρ_sib:=by
      intro j k hk k' hk' he z hz
      let v:Fin (T.p (l*j+1)):=⟨k,hk⟩
      let w:Fin (T.p (l*j+1)):=⟨k',hk'⟩
      have h:=hρSib (l*j) v w (fun h=>he (congrArg Fin.val h)) z
      have hz':‖z-orbitMark T (l*j+1) v‖<r*(c₁*Metric.diam (T.K (l*j+1) v)):=by
        simpa only[ρ,actualCoarseρ,actualTowerIndex,Nat.mod_eq_of_lt hk,actualSideMark,orbitMark,v] using! hz
      simpa only[ρ,actualCoarseρ,actualTowerIndex,Nat.mod_eq_of_lt hk',actualSideMark,orbitMark,w] using! h hz' 
    ρ_nest:=hρN
    size:=by
      intro j i hi
      let v:Fin (T.p (l*j)):=⟨i,hi⟩
      obtain ⟨x,D,hD,hO,hRim,hChild,hLast⟩:=hSize (l*j) v
      have he:l*(j+1)=l*j+l:=Nat.mul_succ l j
      refine ⟨x,D,hD,?_,?_,?_,?_⟩
      · simpa only[X,actualCoarseχ,actualTowerIndex,Nat.mod_eq_of_lt hi,v] using hO
      · simpa only[X,actualCoarseχ,actualTowerIndex,Nat.mod_eq_of_lt hi,v] using hRim
      · intro k hk hp
        let w:Fin (T.p (l*j+l)):=⟨k,he ▸ hk⟩
        have H:=hChild w (Fin.ext hp)
        dsimp only [X,actualCoarseχ]
        rw [he,show actualTowerIndex T (l*j+l) k = w from Fin.ext (Nat.mod_eq_of_lt w.isLt)]
        exact H
      · intro k hk hp
        let w:Fin (T.p (l*j+1)):=⟨k,hk⟩
        have hp':actualChildParent T (l*j) w=v:=Fin.ext hp
        have H:=hLast (actualChildOrdinal T (l*j) w)
        rw[←hp',actualChildParentOrdinal] at H
        simpa only[ρ,actualCoarseρ,actualTowerIndex,Nat.mod_eq_of_lt hk,w] using H
    τ_pth:=fun j k hk=>(hτ j k hk).1
    σ_pth:=fun j k hk=>(hσ j k hk).1
    τ_bdd:=by
      intro j i hi
      let ι:Type:={k:Fin (T.p (l*(j+1)))//k.val%T.p (l*j)=i}
      let O:=actualSideChartChildPiece T.p l X r Λ j i
      have hE:O=actualLiteralTauPiece (X j i) (fun k:ι=>X (j+1) k.val.val) Λ r:=by
        ext z; simp only[O,actualSideChartChildPiece,actualLiteralTauPiece,mem_setOf_eq]
        constructor
        · intro H;exact ⟨H.1,fun k=>H.2 k.val.val k.val.isLt k.property⟩
        · intro H;exact ⟨H.1,fun k hk hp=>H.2 ⟨⟨k,hk⟩,hp⟩⟩
      have H:=actual_literal_side_tau_based_piece (X j i) (fun k:ι=>X (j+1) k.val.val) hΛ hr
        (fun k z hz=>by simpa only[k.property] using hN j k.val.val k.val.isLt z hz)
      rw[←hE] at H
      obtain ⟨P,hP,h0⟩:=UnboundedPlaneCover.bounded_diskcover_any H.1 H.2.1 H.2.2
      have hU:Univ O P:=⟨hP.diff,hP.maps,hP.der,hP.lift⟩
      apply actual_side_bdd_from_bp H.1 hU (by simpa only[Complex.ofReal_div,Complex.ofReal_one] using h0)
      · intro k hk;simpa only[hk.2] using (hτ j k hk.1).1.2.2.1
      · intro k hk;simpa only[hk.2] using (hτ j k hk.1).2
    σ_bdd:=by
      intro j i hi
      let ι:Type:={k:Fin (T.p (l*j+1))//k.val%T.p (l*j)=i}
      let O:=actualSideChartLastPiece d c T.p l X ρ r Λ j i
      have hE:O=actualLiteralSigmaPiece (X j i) (fun k:ι=>actualSideMark d c k.val.val)
        (fun k:ι=>ρ j k.val.val) Λ r:=by
        ext z; simp only[O,actualSideChartLastPiece,actualLiteralSigmaPiece,mem_setOf_eq]
        constructor
        · intro H;exact ⟨H.1,fun k=>H.2 k.val.val k.val.isLt k.property⟩
        · intro H;exact ⟨H.1,fun k hk hp=>H.2 ⟨⟨k,hk⟩,hp⟩⟩
      have H:=actual_literal_side_sigma_based_piece (X j i) (fun k:ι=>actualSideMark d c k.val.val)
        (fun k:ι=>ρ j k.val.val) hΛ hr (fun k=>hρP j k.val.val k.val.isLt)
        (fun k z hz=>by simpa only[k.property] using hρN j k.val.val k.val.isLt z hz)
      rw[←hE] at H
      obtain ⟨P,hP,h0⟩:=UnboundedPlaneCover.bounded_diskcover_any H.1 H.2.1 H.2.2
      have hU:Univ O P:=⟨hP.diff,hP.maps,hP.der,hP.lift⟩
      apply actual_side_bdd_from_bp H.1 hU (by simpa only[Complex.ofReal_div,Complex.ofReal_one] using h0)
      · intro k hk;simpa only[hk.2] using (hσ j k hk.1).1.2.2.1
      · intro k hk;simpa only[hk.2] using (hσ j k hk.1).2
    }
  exact ⟨M,rfl,rfl,rfl,rfl⟩

end GeneralMultibrot.ActualNormalizedFilledEnd
