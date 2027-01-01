/-
Private general-degree Multibrot AL3.0. Construct BOTH
actual smaller filled subdisks of the original planar model
restriction and their genuine marked proper return of
degree exactly d. The real one-hole charts are globally
bijective only for these true planar subdomains. All degree
comparisons are the actual physical regular fibers.
-/
module
public import GeneralMultibrot.ActualALModelBushRestriction
public import GeneralMultibrot.ActualALPLRestrictionExact
public import GeneralMultibrot.ActualFilledEndData

@[expose] public section
open Set Filter Topology Complex Function Bornology
open GeneralMultibrot GeneralMultibrot.CanonicalFullContinuum GeneralMultibrot.CanonicalDeckStrip
open GeneralMultibrot.BoundedCoverWidth (verticalStrip)
open GeneralMultibrot.ActualFilledEndData GeneralMultibrot.ActualPeriodicPhysicalFullTower
open GeneralMultibrot.ActualALModelBushRestriction GeneralMultibrot.LittleReturnGeometry GeneralMultibrot.LittleCycleDynamics
noncomputable section
namespace GeneralMultibrot.ActualALModelFilledPair
set_option maxHeartbeats 2000000

/-- Any genuine bounded simply connected physical disk minus
one full nontrivial compact continuum has an actual filled
end chart, with all connectedness/collar premises discharged. -/
theorem actual_AL_filled_one_hole_disk {U K:Set ℂ}
    (hU:IsOpen U)(hUs:IsSimplyConnected U)(hUb:IsBounded U)
    (hK:IsCompact K)(hKc:IsPreconnected K)(hKf:IsPreconnected Kᶜ)
    (hKn:K.Nontrivial)(hKU:K⊆U):Nonempty (FilledEnd (U\K) K):=by
  obtain ⟨φ,θ,E⟩:=exterior_pair_exists hK hKc hKf hKn
  have hYc:IsPreconnected (U\K):=E.conn_sdiff hK.isClosed hU hUs.isPathConnected.isConnected.isPreconnected hKU
  obtain ⟨R,h,A,_,_,_,_,_⟩:=actual_annular_chart hU hUs hUb hK hKc hKf hKn hKU
  have hz:((h/2:ℝ):ℂ)∈verticalStrip h:=by
    change 0<h/2∧h/2<h
    exact ⟨half_pos A.pos,half_lt_self A.pos⟩
  exact actual_filled_end_exists hK hKc hKf hKn (hU.sdiff hK.isClosed)
    (hUb.subset sdiff_subset) hYc ⟨_,A.maps hz⟩ (fun z hz=>hz.2) ⟨U,hU,hKU,subset_rfl⟩

/-- The actual PL model source and target one-hole filled
charts, with the original one-step global inverse compact
component, carry the genuine proper return of exact degree d.
-/
theorem actual_AL_model_filled_pair {d n:ℕ}(hd:2≤d)(hn:0<n){c a:ℂ}
    (R:LittleReturn d c n)(J:ℂ≃ₜℂ)(hJ0:J 0=0)
    (hConj:∀z∈R.U,J (((criticalIter d c)^[n]) z)=criticalIter d a (J z))
    {B:Set ℂ}(hBc:IsCompact B)(hBconn:IsPreconnected B)(hBf:IsPreconnected Bᶜ)
    (hBn:B.Nontrivial)(hB:B⊆littleFill R)(h0:(0:ℂ)∈B)
    (hFB:MapsTo ((criticalIter d c)^[n]) B B)
    (hUS:IsSimplyConnected R.U)(hVS:IsSimplyConnected R.V)(hVB:IsBounded R.V)
    (hProp:IsProperMap R.maps.restrict)
    (hCount:∀w∈R.V,J w≠a→{z:ℂ|z∈R.U∧((criticalIter d c)^[n]) z=w}.ncard=d):
    let F:ℂ→ℂ:=(criticalIter d c)^[n]
    let K:=connectedComponentIn (F ⁻¹'B) 0
    ∃ A₁:FilledEnd (R.U\K) K,∃ A₀:FilledEnd (R.V\B) B,
      Nonempty (MarkedReturn A₁ A₀ F d):=by
  let F:ℂ→ℂ:=(criticalIter d c)^[n]
  let K:=connectedComponentIn (F ⁻¹'B) 0
  obtain ⟨hEq,hKc,hKconn,hKf,hKn,hBK,hKU,hFK⟩:=actual_AL_model_bush_component hd hn R J hJ0 hConj
    hBc hBconn hBf hBn hB h0 hFB
  obtain ⟨M,hCov,hFn,hCount'⟩:=actual_AL_model_bush_cover hd hn R J hJ0 hConj hBc hBconn hBf hBn hB h0 hFB hProp hCount
  have hUB:IsBounded R.U:=R.compactClosure.isBounded.subset subset_closure
  have hBV:B⊆R.V:=hB.trans ((littleFill_subset_U R).trans (subset_closure.trans R.closureIn))
  obtain ⟨A₁⟩:=actual_AL_filled_one_hole_disk R.Uopen hUS hUB hKc hKconn hKf hKn hKU
  obtain ⟨A₀⟩:=actual_AL_filled_one_hole_disk R.Vopen hVS hVB hBc hBconn hBf hBn hBV
  obtain ⟨e,he,G,GM,Gd,hProper,hCap,hAnn,hPhys,hDeg⟩:=actual_return_between_filled_ends A₁ A₀
    (R.Uopen.sdiff hKc.isClosed) (iterate_holo d c n) hFn M hCov hFK
  change ∀w∈A₁.D,A₀.Q (G w)=F (A₁.Q w) at hPhys
  have hQ₁:=actual_filled_base_projection_bijective R.Uopen hUS hUB hKc hKn.nonempty hKU A₁
  have hQ₀:=actual_filled_base_projection_bijective R.Vopen hVS hVB hBc hBn.nonempty hBV A₀
  obtain ⟨w₀,hw₀⟩: (R.V\B).Nonempty:=by
    let z:ℂ:=(A₀.h/2:ℝ)*I
    have hz:z∈CanonicalQuadCore.S A₀.h:=by
      change 0<z.im∧z.im<A₀.h
      simpa [z] using (show 0<A₀.h/2∧A₀.h/2<A₀.h from ⟨half_pos A₀.U.af.h_pos,half_lt_self A₀.U.af.h_pos⟩)
    exact ⟨A₀.P z,A₀.U.af.maps hz⟩
  obtain ⟨w,hw,hwQ⟩:=hQ₀.surjOn hw₀.1
  have hwC:w∉A₀.C:=fun h=>hw₀.2 (hwQ ▸ A₀.Qcap.mapsTo h)
  let U:Set ℂ:={z|z∈A₁.D∧G z=w}
  let V:Set ℂ:={z|z∈R.U\K∧F z=w₀}
  have hImg:A₁.Q '' U=V:=by
    ext z;constructor
    · rintro ⟨v,hv,rfl⟩
      have hvC:v∉A₁.C:=fun h=>hwC (hv.2 ▸ hCap h)
      refine ⟨A₁.exterior ⟨hv.1,hvC⟩,?_⟩
      rw [←hPhys _ hv.1,hv.2,hwQ]
    · intro hz
      obtain ⟨v,hv,hvQ⟩:=hQ₁.surjOn hz.1.1
      have hGv:G v=w:=by
        apply hQ₀.injOn (GM hv) hw
        rw [hPhys _ hv,hvQ,hz.2,hwQ]
      exact ⟨v,⟨hv,hGv⟩,hvQ⟩
  have hNU:U.ncard=e.toNat:=hDeg _ ⟨hw,hwC⟩
  have hNV:V.ncard=d:=hCount' _ hw₀
  have heD:e.toNat=d:=by rw [←hNU,←(hQ₁.injOn.mono (show U⊆A₁.D from fun _ hz=>hz.1)).ncard_image,hImg,hNV]
  exact ⟨A₁,A₀,⟨⟨G,GM,Gd,hProper,hCap,hAnn,hPhys,fun w hw=>heD ▸ hDeg w hw⟩⟩⟩

end GeneralMultibrot.ActualALModelFilledPair
