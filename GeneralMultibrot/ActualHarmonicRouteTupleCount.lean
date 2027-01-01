/- Uniform finite count of full actual route homotopy tuples at each
fixed ordered itinerary, with no chosen finite-sample assumption.
Every coordinate bound is the already verified physical planar marked
arc count, including the exceptional marking-point paths. -/
module
public import GeneralMultibrot.ActualRimRouteClassMeasurable
public import GeneralMultibrot.QuasiAdditivityRouteCount

@[expose] public section
noncomputable section
open Set Filter Topology Function
open scoped Classical Finset
open GeneralMultibrot.RouteOrder GeneralMultibrot.RouteFirstHits
open GeneralMultibrot.ActualPlanarFiniteClassBound GeneralMultibrot.ActualRimRouteClassMeasurable
open GeneralMultibrot.ActualPlanarMarkedRouteCount GeneralMultibrot.ActualPlanarLevelArch
namespace GeneralMultibrot.ActualHarmonicRouteTupleCount
set_option maxHeartbeats 7000000

/-- A uniform count for all genuine finite samples is a bound for
the entire true set of image classes, not just the chosen samples. -/
theorem encard_image_of_finite_samples {Λ β:Type} (M:Set Λ) (f:Λ→β) (b:ℕ)
    (h:∀P:Finset Λ,(↑P:Set Λ)⊆M→(P.image f).card≤b):
    (f '' M).encard≤b:=by
  classical
  by_contra! hgt
  have hnum:((b+1:ℕ):ℕ∞)≤(f '' M).encard:=by
    by_cases ht:(f '' M).encard=⊤
    · rw [ht];exact le_top
    · obtain ⟨n,hn⟩:=ENat.ne_top_iff_exists.1 ht
      rw [←hn] at hgt ⊢
      exact_mod_cast (Nat.succ_le_of_lt (ENat.natCast_lt_natCast.1 hgt))
  obtain ⟨g,hg,hgi⟩:=(Set.le_encard_iff_exists_fin_injective (f '' M) (b+1)).1 hnum
  have H(i:Fin (b+1)):∃x∈M,f x=g i:=hg i
  choose x hx hxe using H
  let P:Finset Λ:=Finset.univ.image x
  have hP:(↑P:Set Λ)⊆M:=by
    intro y hy
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.1 hy
    exact hx i
  have hEq:P.image f=Finset.univ.image g:=by
    ext y
    simp [P,Finset.image_image,Function.comp_def,hxe]
  have hCard:=h P hP
  rw [hEq,Finset.card_image_of_injective _ hgi,Finset.card_univ,Fintype.card_fin] at hCard
  omega

/-- Finite product of class counts for true images of every coordinate.
The domain may be uncountable; no finite sampling premise remains. -/
theorem full_tuple_image_bound {Λ β:Type} {k b:ℕ} (M:Set Λ)
    (f g:Fin k→Λ→β)
    (hf:∀i,(f i '' M).encard≤b) (hg:∀i,(g i '' M).encard≤b):
    ((fun x=>fun i:Fin k=>(f i x,g i x)) '' M).encard≤((b*b)^k:ℕ):=by
  classical
  let H(i:Fin k):Set β:= f i '' M
  let L(i:Fin k):Set β:= g i '' M
  let R:Set (Fin k→β×β):=(fun x=>fun i=>(f i x,g i x)) '' M
  letI hFin:∀i:Fin k,Fintype (H i):=fun i=>(Set.finite_of_encard_le_coe (hf i)).fintype
  letI lFin:∀i:Fin k,Fintype (L i):=fun i=>(Set.finite_of_encard_le_coe (hg i)).fintype
  have hH(r:R)(i:Fin k):(r.val i).1∈H i:=by obtain ⟨x,hx,he⟩:=r.2;exact ⟨x,hx,congrArg (fun q:Fin k→β×β=>(q i).1) he⟩
  have hL(r:R)(i:Fin k):(r.val i).2∈L i:=by obtain ⟨x,hx,he⟩:=r.2;exact ⟨x,hx,congrArg (fun q:Fin k→β×β=>(q i).2) he⟩
  let G: R→(∀i:Fin k,(H i)×(L i)):=fun r i=>(⟨(r.val i).1,hH r i⟩,⟨(r.val i).2,hL r i⟩)
  have hG:Injective G:=by
    intro r s h
    apply Subtype.ext
    funext i
    exact Prod.ext (congrArg (fun q=>((q i).1:β)) h) (congrArg (fun q=>((q i).2:β)) h)
  letI:Finite R:=Finite.of_injective G hG
  letI:Fintype R:=Fintype.ofFinite R
  have hHc(i:Fin k):Fintype.card (H i)≤b:=by
    have he:((Fintype.card (H i):ℕ):ℕ∞)=(H i).encard:=Set.coe_fintypeCard _
    exact_mod_cast he.trans_le (hf i)
  have hLc(i:Fin k):Fintype.card (L i)≤b:=by
    have he:((Fintype.card (L i):ℕ):ℕ∞)=(L i).encard:=Set.coe_fintypeCard _
    exact_mod_cast he.trans_le (hg i)
  have hCard:=Fintype.card_le_of_injective G hG
  have hBound:Fintype.card R≤(b*b)^k:=by
    calc
      _≤Fintype.card (∀i:Fin k,(H i)×(L i)):=hCard
      _=∏i:Fin k,(Fintype.card (H i)*Fintype.card (L i)):=by simp [Fintype.card_pi]
      _≤∏_:Fin k,(b*b):=Finset.prod_le_prod' (fun i _=>Nat.mul_le_mul (hHc i) (hLc i))
      _=(b*b)^k:=by simp
  change R.encard≤((b*b)^k:ℕ)
  rw [←Set.coe_fintypeCard R]
  exact_mod_cast hBound

/-- Genuine physical prefix and terminal route tuple count on any
fixed ordered itinerary. All possible prior filled surfaces contain
only bounded islands; their actual rank is the same uniform bound. -/
theorem actual_fixed_itinerary_tuple_count {Λ Isl:Type} [Fintype Isl]
    {A:Arch ℂ Isl} (Z:Sys A Λ) (B:Rim A) (κ:∀I,B.Cir I) (hκ:∀I,Subsingleton (B.Cir I))
    {R:Isl} {r k:ℕ} (hk:1≤k) (M:Set Λ)
    (hR:∀x∈M,Z.v x 0=some R)
    (hHits:∀x∈M,Z.Hits x k)
    (hV:∀x∈M,∀y∈M,∀j,1≤j→j≤k→Z.v x (Z.M x j)=Z.v y (Z.M y j))
    (hRank:∀T:Set Isl,R∉T→Gen r ↥(A.S T)):
    let b:=Fintype.card Isl+Fintype.card Isl+Fintype.card Isl*Fintype.card Isl*(3*r+3)
    ((fun x=> fun i:Fin k=>(Z.pcls B (i+1) x,Z.lcls B (i+1) x)) '' M).encard≤((b*b)^k:ℕ):=by
  classical
  let b:=Fintype.card Isl+Fintype.card Isl+Fintype.card Isl*Fintype.card Isl*(3*r+3)
  rcases M.eq_empty_or_nonempty with hm|⟨x0,hx0⟩
  · rw [hm,image_empty,encard_empty];exact bot_le
  have hT(i:Fin k)(x:Λ)(hx:x∈M):Z.bef x (i+1)=Z.bef x0 (i+1):=by
    ext J
    constructor <;> rintro ⟨j,hj,hji,he⟩
    · exact ⟨j,hj,hji,(hV x hx x0 hx0 j hj (by have :=i.2;omega)) ▸ he⟩
    · exact ⟨j,hj,hji,(hV x0 hx0 x hx j hj (by have :=i.2;omega)) ▸ he⟩
  have hHit(i:Fin k)(x:Λ)(hx:x∈M):Z.Hits x (i+1):=(hHits x hx).mono (by have :=i.2;omega)
  have hPrior(i:Fin k):R∉Z.bef x0 (i+1):=by
    obtain ⟨J,hJ,_⟩:=hit_new (show 1 ≤ (i:ℕ)+1 from Nat.succ_pos _) (hHit i x0 hx0).ex
    exact (first_hit_prior_excludes_endpoints (hHit i x0 hx0) (by omega) (hR x0 hx0) hJ).1
  apply full_tuple_image_bound M (fun i=>Z.pcls B (i+1)) (fun i=>Z.lcls B (i+1))
  · intro i
    apply encard_image_of_finite_samples M _ b
    intro P hP
    exact actual_finite_prefix_classes B κ P (by omega) (hRank _ (hPrior i))
      (fun x hx=>hHit i x (hP hx)) (fun x hx=>hT i x (hP hx))
      (fun x hx=>(actual_sys_endpoint_circles Z B κ hκ (by omega) (hHit i x (hP hx))).1)
      (fun x hx=>(actual_sys_endpoint_circles Z B κ hκ (by omega) (hHit i x (hP hx))).2.2)
  · intro i
    apply encard_image_of_finite_samples M _ b
    intro P hP
    exact actual_finite_terminal_classes B κ P (by omega) (hRank ∅ (by simp))
      (fun x hx=>hHit i x (hP hx))
      (fun x hx=>(actual_sys_endpoint_circles Z B κ hκ (by omega) (hHit i x (hP hx))).2.1)
      (fun x hx=>(actual_sys_endpoint_circles Z B κ hκ (by omega) (hHit i x (hP hx))).2.2)

end GeneralMultibrot.ActualHarmonicRouteTupleCount
