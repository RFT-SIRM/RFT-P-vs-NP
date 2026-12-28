namespace RFTPvsNP

/-- Finite binary strings used as inputs to decision problems. -/
abbrev Input := List Bool

/-- A decision language over finite binary input strings. -/
abbrev Language := Input → Prop

/-- The complement of a decision language. -/
def languageComplement (L : Language) : Language :=
  fun input => ¬ L input

end RFTPvsNP
