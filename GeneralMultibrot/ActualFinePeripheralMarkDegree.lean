/-
Private general-degree Multibrot AL S4. Count the true peripheral
degree at one selected fine island inside the actual coarse analytic
return. A regular marked target on the actual fine-hole boundary is
used; local inverse sheets come from the genuine larger regular
cover. Uniform compact-hole end filters transfer exactly those
sheets whose mark belongs to the selected compact island. This is
NOT the global coarse degree or the absolute iterate degree.
-/
module
public import GeneralMultibrot.ActualFineRectangleLifts
public import GeneralMultibrot.CanonicalActualPeripheralFiberCount

@[expose] public section
open Set Filter Topology Metric Complex Function
open GeneralMultibrot.ActualFineRectangleLifts GeneralMultibrot.CanonicalFullContinuum
open GeneralMultibrot.CanonicalDeckStrip GeneralMultibrot.CanonicalIdeal
open GeneralMultibrot.CanonicalQuadCore (S)
noncomputable section
namespace GeneralMultibrot.ActualFinePeripheralMarkDegree
set_option maxHeartbeats 2000000

/-- Exact selected-island deck degree at an actual regular boundary
mark. The full coarse return only needs to be regular over a small
neighborhood of that mark; critical points in the compact holes are
allowed. Genuine compact-fiber completeness and full low collars
replace any assumed Euclidean regularity of the boundaries. -/
theorem actual_fine_peripheral_degree_eq_regular_mark {D W X Y K K':Set ℂ}
    {G P Q T R θ θ':ℂ→ℂ}{h k:ℝ}{e:ℤ}(he:0<e)
    (hD:IsOpen D)(hW:IsOpen W)(hG:DifferentiableOn ℂ G D)(hGn:∀z∈D,deriv G z≠0)
    (hGM:MapsTo G D W)(hCov:IsCoveringMap hGM.restrict)(hX:X=D∩G ⁻¹'Y)
    (A:UniversalEnd X (𝓝ˢ K) θ P h)(B:UniversalEnd Y (𝓝ˢ K') θ' Q k)(hK:IsCompact K)
    (Tm:MapsTo T (S h) (S k))(Rm:MapsTo R (S k) (S h))
    (TR:∀z∈S k,T (R z)=z)(RT:∀z∈S h,R (T z)=z)
    (Te:∀z∈S h,Q (T z)=G (P z))(Re:∀z∈S k,G (P (R z))=Q z)
    (Tp:∀z∈S h,T (z+1)=T z+e)
    (Tlow:∀η>0,∃δ>0,∀z∈S h,z.im<δ→(T z).im<η)
    (Rlow:∀η>0,∃δ>0,∀z∈S k,z.im<δ→(R z).im<η)
    {w:ℂ}(hw: w∈K'∧w∈W∧w∈closure Y)(hRegK:∀z∈K,G z=w→z∈D)
    {m:ℕ}(hFin:{z:ℂ|z∈D∧G z=w}.Finite)(hCard:{z:ℂ|z∈D∧G z=w}.ncard=m):
    {z:ℂ|z∈K∧G z=w}.ncard=e.toNat:=by
  classical
  obtain ⟨r,hr,hrW⟩:=Metric.isOpen_iff.mp hW w hw.2.1
  let C:=ball w r
  have hwC:w∈C:=mem_ball_self hr
  obtain ⟨L,hL,hDis,hFull⟩:=actual_complete_rectangle_sheet_family isOpen_ball (convex_ball _ _) hD hG hGn hGM hCov
    (k:=id) differentiableOn_id hrW (fun _ _ _ _ h=>h) hwC hFin hCard
  have hEq(j:Fin m)(v:ℂ)(hv:v∈C):G (L j v)=v:=(hL j).2.2.2 v hv
  have hPointInj(v:ℂ)(hv:v∈C):Injective (fun j=>L j v):=by
    intro i j hi
    by_contra hne
    exact disjoint_left.mp (hDis i j hne) (mem_image_of_mem _ hv) ⟨v,hv,hi.symm⟩
  have hPointFull(v:ℂ)(hv:v∈C)(z:ℂ)(hz:z∈D)(heq:G z=v):∃j:Fin m,L j v=z:=by
    have hZ:z∈D∩G ⁻¹'(id '' C):=⟨hz,⟨v,hv,heq.symm⟩⟩
    obtain ⟨j,u,hu,he⟩:=mem_iUnion.mp (hFull.symm ▸ hZ)
    have huv:u=v:=(hEq j u hu).symm.trans ((congrArg G he).trans heq)
    exact ⟨j,huv ▸ he⟩
  let Good:Set (Fin m):={j|L j w∈K}
  let Bad:Set ℂ:=(fun j:Fin m=>L j w) '' Goodᶜ
  have hBadFin:Bad.Finite:=(Set.toFinite Goodᶜ).image _
  have hDisKB:Disjoint K Bad:=by rw [disjoint_left];rintro z hz ⟨j,hj,rfl⟩;exact hj hz
  obtain ⟨U,V,hU,hV,hKU,hBV,hUV⟩:=normal_separation hK.isClosed hBadFin.isClosed hDisKB
  obtain ⟨τ₀,hτ₀,hNearU⟩:=A.af.low U (hU.mem_nhdsSet.mpr hKU)
  obtain ⟨τ,hτ,hτh,hττ,δ,hδ,hCount⟩:=actual_peripheral_deck_eq_physical_fiber he A.af B.af Tm Rm RT TR Te Re Tp Tlow Rlow τ₀ hτ₀
  obtain ⟨O,hO,hNearO⟩:=A.onto τ hτ
  have hKO:K⊆interior O:=fun z hz=>mem_interior_iff_mem_nhds.mpr (mem_nhdsSet_iff_forall.mp hO z hz)
  have hEvent:∀ᶠ v in 𝓝 w,∀j:Fin m,(j∈Good→L j v∈interior O)∧(j∉Good→L j v∈V):=by
    apply Filter.eventually_all.mpr
    intro j
    have hCont:ContinuousAt (L j) w:=(hL j).1.continuousOn.continuousAt (isOpen_ball.mem_nhds hwC)
    by_cases hj:j∈Good
    · exact (hCont.tendsto.eventually (isOpen_interior.mem_nhds (hKO hj))).mono
        (fun v hv=>⟨fun _=>hv,fun h=>False.elim (h hj)⟩)
    · exact (hCont.tendsto.eventually (hV.mem_nhds (hBV ⟨j,hj,rfl⟩))).mono
        (fun v hv=>⟨fun h=>False.elim (hj h),fun _=>hv⟩)
  obtain ⟨N,hN,hNδ⟩:=B.onto δ hδ
  have hNw:N∈𝓝 w:=mem_nhdsSet_iff_forall.mp hN w hw.1
  let M:Set ℂ:={v|∀j:Fin m,(j∈Good→L j v∈interior O)∧(j∉Good→L j v∈V)}
  obtain ⟨v,hv,hvY⟩:=mem_closure_iff_nhds.mp hw.2.2 (C∩M∩N)
    (inter_mem (inter_mem (isOpen_ball.mem_nhds hwC) hEvent) hNw)
  obtain ⟨u,hu,huEq⟩:=hNδ ⟨hv.2,hvY⟩
  have huK:u∈S k:=⟨hu.1,hu.2.trans_le (min_le_right _ _)⟩
  have huδ:u.im<δ:=hu.2.trans_le (min_le_left _ _)
  have hGoodImage:(fun j:Fin m=>L j w) '' Good={z:ℂ|z∈K∧G z=w}:=by
    ext z;constructor
    · rintro ⟨j,hj,rfl⟩;exact ⟨hj,hEq j w hwC⟩
    · intro hz
      obtain ⟨j,hj⟩:=hPointFull w hwC z (hRegK z hz.1 hz.2) hz.2
      exact ⟨j,by change L j w∈K;rw [hj];exact hz.1,hj⟩
  have hFiberImage:(fun j:Fin m=>L j v) '' Good={z:ℂ|z∈P '' S τ∧G z=Q u}:=by
    ext z;constructor
    · rintro ⟨j,hj,rfl⟩
      have hZ:X= D∩G ⁻¹'Y:=hX
      have hXj:L j v∈X:=hZ.symm ▸ (show L j v∈D∩G ⁻¹'Y from
        ⟨(hL j).2.1 hv.1.1,by change G (L j v)∈Y;rw [hEq j v hv.1.1];exact hvY⟩)
      have hOj:L j v∈O:=interior_subset ((hv.1.2 j).1 hj)
      have hL:=hNearO ⟨hOj,hXj⟩
      rw [min_eq_left hτh.le] at hL
      exact ⟨hL,(hEq j v hv.1.1).trans huEq.symm⟩
    · rintro ⟨⟨z',hz',rfl⟩,hzG⟩
      have hzX:P z'∈X:=A.af.maps ⟨hz'.1,hz'.2.trans hτh⟩
      have hzD:P z'∈D:=(hX ▸ hzX).1
      have hzv:G (P z')=v:=hzG.trans huEq
      obtain ⟨j,hj⟩:=hPointFull v hv.1.1 (P z') hzD hzv
      refine ⟨j,?_,hj⟩
      by_contra hn
      have hBadV:P z'∈V:=hj ▸ (hv.1.2 j).2 hn
      have hGoodU:P z'∈U:=hNearU z' ⟨hz'.1,hz'.2.trans hτh⟩ (hz'.2.trans hττ)
      exact disjoint_left.mp hUV hGoodU hBadV
  calc
    {z:ℂ|z∈K∧G z=w}.ncard=((fun j:Fin m=>L j w) '' Good).ncard:=by rw [hGoodImage]
    _=Good.ncard:=Set.ncard_image_of_injective _ (hPointInj w hwC)
    _=((fun j:Fin m=>L j v) '' Good).ncard:=(Set.ncard_image_of_injective _ (hPointInj v hv.1.1)).symm
    _=e.toNat:=by rw [hFiberImage,hCount u huK huδ]

end GeneralMultibrot.ActualFinePeripheralMarkDegree
