#!/usr/bin/env ruby
# frozen_string_literal: true

# Keep the paper index, comparator and recorded axiom audit in agreement.
require "json"
require_relative "palomar/validate-formalization"

Dir.chdir(File.expand_path("..", __dir__))
FormalizationTemplate.validate("formalization.yaml")
metadata = FormalizationTemplate.load_document("formalization.yaml")
config = JSON.parse(File.read("comparator.json"))
statements = metadata.fetch("alignment").fetch("statements")
names = config.fetch("theorem_names")
abort "Expected a nonempty list of distinct theorems" if names.empty? || names.uniq != names
abort "The metadata and comparator name different theorems" unless
  statements.map { |item| item.fetch("lean") }.sort == names.sort

allowed = %w[propext Classical.choice Quot.sound]
abort "Unexpected comparator axiom list" unless config.fetch("permitted_axioms").sort == allowed.sort
abort "Unexpected metadata axiom list" unless metadata.fetch("status").fetch("axioms").sort == allowed.sort

audit = File.readlines("validation/Axioms.lean").filter_map { |line| line[/^#print axioms (\S+)/, 1] }
abort "The axiom audit is empty or contains duplicates" if audit.empty? || audit.uniq != audit
missing = names - audit
abort "#{missing.join(', ')} missing from the axiom audit" unless missing.empty?
statements.each do |item|
  file = item.fetch("module").tr(".", "/") + ".lean"
  abort "No source file for #{item.fetch('lean')}" unless File.file?(file)
end
puts "Checked metadata for #{names.length} compared theorems and #{audit.length} audited declarations."
