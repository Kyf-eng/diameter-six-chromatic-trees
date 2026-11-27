import DiameterSix.Reconstruction.SlopeLayer

/-! Induction step for one joint wing type. Only larger resonant multiples
are taken as known. No hypothesis identifies an individual current wing. -/
namespace DiameterSix.Slope
open Classical Polynomial
open scoped Polynomial BigOperators
noncomputable section
local instance : CharZero PoleField := charZero_of_injective_algebraMap (algebraMap ℂ PoleField).injective

abbrev Kind := ℕ × ℕ

def slice (W : Multiset Wing) (r : Kind) : Multiset Wing := W.filter (fun w => wingType w = r)

private theorem equal_filtered_types {V W : Multiset Wing} (ht : V.map wingType = W.map wingType)
    (P : Kind → Prop) [DecidablePred P] :
    (V.filter (fun v => P (wingType v))).map wingType =
      (W.filter (fun v => P (wingType v))).map wingType := by
  simpa only [Multiset.filter_map] using congrArg (Multiset.filter P) ht

private theorem divide (W : Multiset Wing) (k a : ℕ) (res : Kind → Prop) [DecidablePred res]
    (hr : res (k,a)) :
    W = W.filter (fun w => ¬ res (wingType w)) +
      (W.filter (fun w => res (wingType w) ∧ wingType w ≠ (k,a)) + slice W (k,a)) := by
  apply Multiset.ext.mpr
  intro w
  by_cases eq : wingType w = (k,a)
  · simp [slice,Multiset.count_filter,eq,hr]
  · by_cases h : res (wingType w) <;> simp [slice,Multiset.count_filter,eq,h]

private theorem larger_source {k a : ℕ} (hk : 0 < k) (ha : 0 < a) (w : Wing)
    (hw : 0 < w.2.card) (h : (pole k a)^w.2.card * (slopeEmbed hk RatFunc.X)^w.1 = 1)
    (hne : wingType w ≠ (k,a)) : k < w.2.card ∧ 0 < w.1 := by
  have hv := (resonant_iff hk a w.2.card w.1).mp h
  have hle := Nat.le_of_dvd hw hv.2
  constructor
  · apply lt_of_le_of_ne hle
    rintro he
    have e : k*w.1 = k*a := by
      simpa only [←he, Nat.mul_comm a k] using hv.1
    exact hne (Prod.ext he.symm (Nat.eq_of_mul_eq_mul_left hk e))
  · apply Nat.pos_of_ne_zero
    rintro e
    have := Nat.mul_pos ha hw
    rw [e,mul_zero] at hv
    omega

private theorem map_roots {k a : ℕ} (hk : 0 < k) (x : PoleField) (W : Multiset Wing) :
    let emb := slopeEmbed hk
    let z := emb RatFunc.X
    let η := z/x
    let β := fun p : Multiset ℕ => (1-(η-1)*emb (wingPoolSignature p))/(k : PoleField)
    let cur := slice W (k,a)
    cur.map (rootAt z η 1) = (cur.map Prod.snd).map β ∧
      cur.map (rootAt z η η) = ((cur.map Prod.snd).map β).map (fun v => v+(η-1)/k) := by
  dsimp only
  have sig (p : Multiset ℕ) :
      slopeEmbed hk (wingPoolSignature p) = (p.map (residue (slopeEmbed hk RatFunc.X))).sum := by
    simp [wingPoolSignature, map_multiset_sum,Multiset.map_map,Function.comp_def,residue]
  constructor <;> simp only [Multiset.map_map,Function.comp_def] <;>
    apply Multiset.map_congr rfl <;> intro w hw
  · have eq := congrArg Prod.fst (Multiset.mem_filter.mp hw).2
    change w.2.card = k at eq
    simp only [rootAt,eq,sig]
  · have eq := congrArg Prod.fst (Multiset.mem_filter.mp hw).2
    change w.2.card = k at eq
    rw [rootAt,eq,sig]
    ring

/-- Recover all occurrences of (k,a) when a>0 and the centre is bare.
The only induction hypotheses concern strictly larger wing arities. -/
theorem recover_slice {k a d : ℕ} (hk : 0 < k) (ha : 0 < a) (hd : 0 < d)
    {p q : Multiset ℕ} {W V : Multiset Wing}
    (posW : ∀ w ∈ W, 0 < w.2.card) (posV : ∀ w ∈ V, 0 < w.2.card)
    (types : W.map wingType = V.map wingType) (total : totalPool p W = totalPool q V)
    (obs : ∀ x z t : JetField, x ≠ 0 → t ≠ 0 → 1-t ≠ 0 →
      twoProducts 0 d p W x z t (z/x) = twoProducts 0 d q V x z t (z/x))
    (higher : ∀ m b, k < m → 0 < b → slice W (m,b) = slice V (m,b)) :
    slice W (k,a) = slice V (k,a) := by
  let emb := slopeEmbed hk
  let z := emb RatFunc.X
  let x := pole k a
  let η := z/x
  let res := fun r : Kind => x^r.1*z^r.2 = 1
  have hres : res (k,a) := (resonant_iff hk a k a).mpr ⟨Nat.mul_comm _ _,dvd_refl _⟩
  have hx : x ≠ 0 := by
    intro h
    change x^k*z^a = 1 at hres
    simp [h, zero_pow hk.ne'] at hres
  let old := fun s : Multiset Wing => s.filter (fun w => res (wingType w) ∧ wingType w ≠ (k,a))
  let out := fun s : Multiset Wing => s.filter (fun w => ¬ res (wingType w))
  let cur := fun s : Multiset Wing => slice s (k,a)
  let hits := fun s : Multiset Wing => old s + cur s
  have old_eq : old W = old V := by
    apply Multiset.ext.mpr
    intro w
    by_cases hn : res (wingType w) ∧ wingType w ≠ (k,a)
    · by_cases hp : 0 < w.2.card
      · have le := larger_source hk ha w hp hn.1 hn.2
        have he := congrArg (Multiset.count w) (higher w.2.card w.1 le.1 le.2)
        have hi : wingType w = (w.2.card,w.1) := rfl
        simp only [old, Multiset.count_filter, if_pos hn]
        simpa only [slice, Multiset.count_filter, if_pos hi] using he
      · have hW : w ∉ W := fun h => hp (posW w h)
        have hV : w ∉ V := fun h => hp (posV w h)
        simp [old,Multiset.count_filter,Multiset.count_eq_zero.mpr hW,Multiset.count_eq_zero.mpr hV]
    · simp [old,Multiset.count_filter,hn]
  have outTypes : (out W).map wingType = (out V).map wingType :=
    equal_filtered_types types (fun r => ¬res r)
  have curTypes : (cur W).map wingType = (cur V).map wingType :=
    equal_filtered_types types (fun r => r=(k,a))
  have hitTypes : (hits W).map wingType = (hits V).map wingType := by
    simp only [hits,Multiset.map_add,old_eq,curTypes]
  have hitcard : (hits W).card = (hits V).card := by
    simpa using congrArg Multiset.card hitTypes
  let β := fun pool : Multiset ℕ => (1-(η-1)*emb (wingPoolSignature pool))/(k : PoleField)
  let unknown := fun s : Multiset Wing => ((cur s).map Prod.snd).map β
  let δ := (η-1)/k
  let op := twoColourOperator (wingPolynomial ((old W).map (rootAt z η 1)))
    (wingPolynomial ((old W).map (rootAt z η η))) (x^d) δ
  have value (s : Multiset Wing) (c : Multiset ℕ) (valid : ∀ w ∈ s, 0 < w.2.card) (o : old s = old W) :
      PowerSeries.coeff PoleField[X] (hits s).card (normalized z x d c s) =
        C (outsideConstant z x (out s)) * C (((hits s).map (scale (K := PoleField))).prod) *
          op (wingPolynomial (unknown s)) := by
    have good (w : Wing) (hm : w ∈ hits s) : mon z x w = 1 ∧ 0 < w.2.card := by
      rcases Multiset.mem_add.mp hm with ho | hc
      · have hw := Multiset.mem_filter.mp ho
        exact ⟨hw.2.1,valid w hw.1⟩
      · have hw := Multiset.mem_filter.mp hc
        exact ⟨show res (wingType w) by rw [hw.2]; exact hres,valid w hw.1⟩
    have maps := map_roots (a := a) hk x s
    have lay := local_measurement z x d c (out s) (hits s) good
      ((old W).map (rootAt z η 1)) ((old W).map (rootAt z η η)) (unknown s) δ
      (by dsimp only [hits]; rw [Multiset.map_add,o]; exact congrArg _ maps.1)
      (by dsimp only [hits]; rw [Multiset.map_add,o]; exact congrArg _ maps.2)
    exact (congrArg (fun u => PowerSeries.coeff _ (hits s).card (normalized z x d c u))
      (divide s k a res hres)).trans lay
  have commonB : outsideConstant z x (out W) = outsideConstant z x (out V) := by
    let f := fun r : Kind => 1-x^r.1*z^r.2
    have e := congrArg (fun u : Multiset Kind => (u.map f).prod) outTypes
    simpa only [outsideConstant,Multiset.map_map,Function.comp_def,f,wingType,mon] using e
  have commonS : ((hits W).map (scale (K := PoleField))).prod = ((hits V).map (scale (K := PoleField))).prod := by
    have e := congrArg (fun s => (s.map (fun r : Kind => -(r.1 : PoleField))).prod) hitTypes
    simpa [scale,wingType,Multiset.map_map,Function.comp_def] using e
  have Bne : outsideConstant z x (out V) ≠ 0 := by
    intro he
    obtain ⟨w,hw,hw'⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
    exact (Multiset.mem_filter.mp hw).2 (sub_eq_zero.mp hw').symm
  have Sne : ((hits V).map (scale (K := PoleField))).prod ≠ 0 := by
    intro he
    obtain ⟨w,hw,h0⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp he)
    have hV : w ∈ V := (Multiset.mem_add.mp hw).elim
      (fun h => (Multiset.mem_filter.mp h).1) (fun h => (Multiset.mem_filter.mp h).1)
    exact (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr (posV w hV).ne') : scale w ≠ (0:PoleField)) h0
  have eq := normalized_eq_of_measurements total obs z x hx (z_pow_ne_one emb)
  have l := value W p posW rfl
  rw [eq,hitcard,value V q posV old_eq.symm,commonB,commonS] at l
  have lop := mul_left_cancel₀ (mul_ne_zero (C_ne_zero.mpr Bne) (C_ne_zero.mpr Sne)) l.symm
  have pools : (cur W).map Prod.snd = (cur V).map Prod.snd :=
    recoverAtLeafySlope emb _ _ hk ha hd x hres lop
  have decode (s : Multiset Wing) : ((cur s).map Prod.snd).map (fun P => (a,P)) = cur s := by
    rw [Multiset.map_map]
    conv_rhs => rw [←Multiset.map_id (cur s)]
    apply Multiset.map_congr rfl
    intro w hw
    exact Prod.ext (congrArg Prod.snd (Multiset.mem_filter.mp hw).2).symm rfl
  exact (decode W).symm.trans ((congrArg (Multiset.map (fun P => (a,P))) pools).trans (decode V))

end
end DiameterSix.Slope
