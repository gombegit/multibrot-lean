/- Lift the literal already-chosen small canonical fixedness to ANY
prescribed larger positive Green output inside the true analytic room.
All intermediate actual projectors are constructed, and no rank of
the larger projector is asserted. -/
module
public import GeneralMultibrot.ActualPrimitiveConstructedProjectionLadder
public import GeneralMultibrot.ActualPrimitiveExplicitUpperBandLadder
public import GeneralMultibrot.ActualPrimitivePreservedLowerCutoffExtend
@[expose] public section
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory
open NoWanderingDomains GeneralMultibrot
open GeneralMultibrot.ActualPrimitiveBanachSlice
open GeneralMultibrot.ActualPrimitiveMatedGreenReferenceFamily
open GeneralMultibrot.ActualPrimitiveFixedLabelProjectionData
open GeneralMultibrot.ActualPrimitiveLiteralTanRestriction
open GeneralMultibrot.ActualPrimitiveConstructedProjectionLadder
open GeneralMultibrot.ActualPrimitiveExplicitUpperBandLadder
open GeneralMultibrot.ActualPrimitivePreservedLowerCutoffExtend
open GeneralMultibrot.ActualPrimitivePhysicalGreenCollarGeometry
open GeneralMultibrot.RigidityGlobalTransfer (conjugateIter)
namespace GeneralMultibrot.ActualPrimitiveCanonicalProjectionLiftHeight
set_option autoImplicit false
set_option maxHeartbeats 6000000

theorem actual_canonical_projection_lift_height
    {d:ℕ}(hd:2≤d){y:ℂ}(hy:y∈multibrotSet d)
    {H:ℂ≃ₜℂ}{βH:BeltramiCoeff}(hH:IsQCAnalytic H βH)(hH0:H 0=0)
    (hHy:∀ᵐ z:ℂ,z∈filledJuliaSet d y→DifferentiableAt ℂ H z)
    {X V:Set ℂ}(hX:IsOpen X)(hX0:(0:ℂ)∈X)(hV:V⊆X)
    (q₀:Tan d X)(hBase:EqOn (fn q₀) (conjugateIter d y H) X)
    (hJet:iteratedDeriv d (conjugateIter d y H) (H 0)=(d.factorial:ℂ))
    {ξ a' a e₀ h₀ b₀ c₀ T:ℝ}(ha':0<a')(haa:a'<a)
    (he₀:0<e₀)(heh:e₀<h₀)(hhb:h₀<b₀)(hbc:b₀<c₀)(hcξ:c₀<ξ)
    (hce:c₀/(d:ℝ)<e₀)(hac:a<c₀/(d:ℝ))(heT:e₀<T)(hTξ:T<ξ)
    (hCap:cap d y H ξ⊆X)
    {χ₀:ℂ→ℝ}(hχ₀:ContDiff ℝ 1 χ₀)(hI₀:∀z,χ₀ z∈Icc (0:ℝ) 1)
    (hLow₀:∀z,matedGreen d y H z≤a'→χ₀ z=0)
    (hPlateau₀:∀z,matedGreen d y H z∈Icc a b₀→χ₀ z=1)
    (hHigh₀:∀z,c₀≤matedGreen d y H z→χ₀ z=0)
    (B:Projection d y H V (tanRestrict hV q₀) a' a h₀ b₀ c₀ e₀ χ₀):
    ∃h b c:ℝ,∃χ:ℂ→ℝ,∃A:Projection d y H X q₀ a' a h b c T χ,
      ∀ᶠ q in 𝓝 q₀,(B.proj (tanRestrict hV q)=tanRestrict B.sub (tanRestrict hV q)↔
        A.proj q=tanRestrict A.sub q):=by
  obtain ⟨N,e,h,b,c,hE0,hH0',hB0,hC0,hEN,hOrd,hAdj⟩:=
    actual_explicit_upper_band_ladder hd he₀ heh hhb hbc hcξ hce hac heT hTξ
  have hN:0<N:=by
    by_contra hn
    have h0:N=0:=by omega
    rw[h0,hE0] at hEN
    linarith
  let E(i:ℕ):ℝ:=e (min i N)
  let Ht(i:ℕ):ℝ:=h (min i N)
  let Bnd(i:ℕ):ℝ:=b (min i N)
  let Cnd(i:ℕ):ℝ:=c (min i N)
  have hE0':E 0=e₀:=by simp[E,hE0]
  have hH0'':Ht 0=h₀:=by simp[Ht,hH0']
  have hB0':Bnd 0=b₀:=by simp[Bnd,hB0]
  have hC0':Cnd 0=c₀:=by simp[Cnd,hC0]
  have hET:E N=T:=by simp[E,hEN]
  have hOrd'(i:ℕ):0<E i∧a<Ht i∧E i<Ht i∧Ht i<Bnd i∧Bnd i<Cnd i∧
      Cnd i<ξ∧a<Cnd i/(d:ℝ)∧Cnd i/(d:ℝ)<E i:=by
    obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩:=hOrd (min i N) (min_le_right _ _)
    exact ⟨h1,h6.trans (h7.trans h2),h2,h3,h4,h5,h6,h7⟩
  have hAdj'(i:ℕ):E i≤E (i+1)∧Cnd (i+1)/(d:ℝ)<E i:=by
    by_cases hi:i<N
    · obtain ⟨h1,_,_,h4,_⟩:=hAdj i hi
      have hcn:c (i+1)/(d:ℝ)<e i:=
        (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)).trans_lt h4
      simpa[E,Cnd,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi)] using And.intro h1.le hcn
    · have hle:N ≤ i:=by omega
      have hle':N ≤ i+1:=by omega
      simpa[E,Cnd,min_eq_right hle,min_eq_right hle'] using
        And.intro (le_refl (e N)) (hOrd N le_rfl).2.2.2.2.2.2
  have hMono(j:ℕ)(hj:j≤N):b 0≤b j:=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      have hlt:j<N:=by omega
      exact (ih hlt.le).trans (hAdj j hlt).2.1.le
  have hBnd(i:ℕ):b₀≤Bnd i:=hB0 ▸ hMono _ (min_le_right _ _)
  have hab₀:a<b₀:=hac.trans (hce.trans (heh.trans hhb))
  obtain ⟨κ,hκ,hκI,hκLow,hκPlat,hκHigh,hκEq,hκCut⟩:=
    actual_preserved_lower_cutoff_extend hd y H.symm haa hab₀ χ₀ hχ₀ hI₀
      hLow₀ hPlateau₀ Bnd Cnd hBnd (fun i=>(hOrd' i).2.2.2.2.1)
  let χ(i:ℕ):ℂ→ℝ:=if i=0 then χ₀ else κ i
  have hχ0:χ 0=χ₀:=by simp[χ]
  have hχ(i:ℕ):ContDiff ℝ 1 (χ i)∧(∀z,χ i z∈Icc (0:ℝ) 1)∧
      (∀z,matedGreen d y H z≤a'→χ i z=0)∧
      (∀z,matedGreen d y H z∈Icc a (Bnd i)→χ i z=1)∧
      (∀z,Cnd i≤matedGreen d y H z→χ i z=0):=by
    by_cases hi:i=0
    · subst i
      rw[hχ0,hB0',hC0'];exact ⟨hχ₀,hI₀,hLow₀,hPlateau₀,hHigh₀⟩
    · simp only[χ,if_neg hi];exact ⟨hκ i,hκI i,hκLow i,hκPlat i,hκHigh i⟩
  have hCut(i:ℕ)(z:ℂ)(hz:matedGreen d y H z≤min (Bnd (i+1)) (Bnd i)):
      χ (i+1) z=χ i z:=by
    by_cases hi:i=0
    · subst i
      have h:=hκEq 1 z ((hz.trans (min_le_right _ _)).trans_eq hB0')
      simpa[χ] using h
    · simpa[χ,hi,Nat.succ_ne_zero] using hκCut (i+1) i z hz
  obtain ⟨L,hL⟩ : ∃L:Projection d y H V (tanRestrict hV q₀) a' a (Ht 0) (Bnd 0) (Cnd 0) (E 0) (χ 0),
      ∀ v, (B.proj v=tanRestrict B.sub v ↔ L.proj v=tanRestrict L.sub v) := by
    rw[hH0'',hB0',hC0',hE0',hχ0]
    exact ⟨B, fun _ => Iff.rfl⟩
  obtain ⟨n,hn⟩:∃n:ℕ,N=n+1:=⟨N-1,by omega⟩
  obtain ⟨A,hA⟩:=actual_constructed_finite_projection_ladder hd hy hH hH0 hHy hX hX0 hV
    q₀ hBase hJet ha' haa hCap hOrd' hAdj' hχ hCut L n
  have hT:E (n+1)=T:=by rw[←hn];exact hET
  rw[←hT]
  refine ⟨_,_,_,_,A,?_⟩
  filter_upwards[hA] with q hq
  exact (hL _).trans hq
end GeneralMultibrot.ActualPrimitiveCanonicalProjectionLiftHeight
